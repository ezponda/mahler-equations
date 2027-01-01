import ArticleOne.BEstimate
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {e : S → ℕ} {h d M b D x : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem no_entries [IsEmpty I] (P : Poly I) : P.totalDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro s _
  have E : s = 0 := by ext i; exact isEmptyElim i
  simp [E]

set_option maxHeartbeats 600000 in
theorem uniform_normal (s : ℕ) (size : S.card ≤ s)
    (hs : Bases S) (norm : Normal S M e) (hm : 0 < M) (hb : 0 < b)
    (a : I → Weight S M b D) (hi : Independent fun i => (a i).seq)
    (P : Poly I) (sh : Short h P) (nz : P ≠ 0) (deg : P.totalDegree ≤ d)
    (gx : ∀ i : S, i.val ≤ x) (bx : b*(D+1) ≤ x) (dx : d ≤ x)
    (mx : M ≤ 2^x) (ix : Fintype.card I ≤ x) :
    (eval (series a) P).order + 1 ≤ (↑((h+1)*2^price s x) : ℕ∞) := by
  induction s using Nat.strong_induction_on generalizing S I e M h d x with
  | h s ih =>
    by_cases zero : P.totalDegree = 0
    · obtain ⟨n,k,t⟩ := base_case P sh nz zero (series a)
      apply le_trans (add_le_add_left (PowerSeries.order_le _ k) 1)
      exact_mod_cast t.trans (Nat.le_mul_of_pos_right (h+1) (show 0 < 2^price s x by positivity))
    have Is : Nonempty I := by
      by_contra! hI
      exact zero (no_entries P)
    have Ss : Nonempty S := by
      by_contra! hS
      exact zero (by let := empty_list a hi; exact no_entries P)
    obtain ⟨g⟩ := Ss
    have sc := Finset.card_erase_add_one g.property
    have sp : 0 < s := by omega
    let k := 2*Fintype.card I-1
    have ke : k+1 = 2*Fintype.card I := by
      have := Fintype.card_pos (α := I)
      unfold k; omega
    obtain ⟨y,r,l,z,B,Y,A,card,_,gl,root,eq,iy,ia,inc,dif⟩ := rotations a hs norm g hm hb hi k
    obtain ⟨Q,qn,ql,qd,ev⟩ := basis_change a hm hb B P sh nz
    let U := groupVars y r Q
    have un : U ≠ 0 := ((groupVars y r).injective.ne qn).trans_eq (map_zero _)
    have ul : TableBound h d U := group_bound Q ql (qd.trans deg)
    let X := fun j => combine a hm hb (B (.inr j))
    have value : tableEval U (series Y) (series X) = eval (series a) P := by
      have E : series Y = fun i => series (fun j => combine a hm hb (B j)) (.inl i) := by
        funext i; exact congrArg PowerSeries.mk (eq i)
      rw [E]
      exact (group_eval Q (series fun j => combine a hm hb (B j))).trans ev
    rw [← value]
    by_cases z0 : U.totalDegree = 0
    · obtain ⟨F,fn,fb,fe⟩ := table_zero ul un z0 (series Y) (series X)
      rw [fe]
      apply (one_estimate hs norm g hm Y iy F fn fb (gx g) bx dx mx).trans
      exact_mod_cast Nat.mul_le_mul_left (h+1) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (single_le s x))
    let T := M*g.val^(b*(D+1)+l)
    have gp := lt_trans Nat.zero_lt_one (hs.gt g)
    have pt : 0 < T := Nat.mul_pos hm (pow_pos gp _)
    have hk : k+1 = 2*(y+r) := by rw [card,ke]
    have sk : y+r ≤ x := card.trans_le ix
    have tm : T ≤ 2^nextSize x := next_mod (gx g) bx (by omega : k+1 ≤ 2*x) mx gl
    have zz := root.ne_zero (pow_ne_zero _ gp.ne')
    obtain ⟨W,F,G,iw,fn,gn,fb,gb,le⟩ :=
      rotated_split U ul (Nat.pos_of_ne_zero z0) hk z zz pt (series Y) (series X) inc A ia dif
    obtain ⟨len,dl,fl,ml⟩ := sizes hk sk dx
    have nx := size_le x
    have L := one_estimate hs norm g hm Y iy F fn fb ((gx g).trans nx) (bx.trans nx) ml
      (mx.trans (Nat.pow_le_pow_right (by decide) nx))
    obtain ⟨hs',norm'⟩ := smaller hs norm g (b*(D+1)+l)
    have shG : Short ( (k+1)*ell r (k+1) d*(h+d*T)) (MvPolynomial.map includeZ G) := by
      intro m n hn
      rw [coeff_map]
      change PowerSeries.coeff n ((G.coeff m : Polynomial K) : PowerSeries K) = _
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((gb.2 m).trans_lt hn)
    have dg : (MvPolynomial.map includeZ G).totalDegree ≤ ell r (k+1) d := by
      apply Finset.sup_le
      intro m mem
      apply le_trans _ gb.1
      apply le_totalDegree (s := m)
      apply mem_support_iff.mpr
      intro b0
      apply mem_support_iff.mp mem
      rw [coeff_map,b0,map_zero]
    have ne := ((map_injective includeZ (Polynomial.coe_injective K)).ne gn).trans_eq (map_zero _)
    have R := ih (s-1) (by omega) (by exact (show (S.erase g.val).card ≤ s-1 by omega))
      hs' norm' pt W iw _ shG ne dg
      (fun i => (gx ⟨i.val,(Finset.mem_erase.mp i.property).2⟩).trans nx)
      (bx.trans nx) dl tm (by rw [Fintype.card_fin]; exact len)
    rw [← apply_series] at R
    have H := price_join (s := s-1) (next_height (h := h) dx fl tm) le L R
    rwa [Nat.sub_add_cancel sp] at H
end I6B.Elim
