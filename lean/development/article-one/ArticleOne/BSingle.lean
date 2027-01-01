import ArticleOne.BDescend
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {S : Alphabet} {M b D Q h : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

def series (a : I → Weight S M b D) (i : I) := PowerSeries.mk (a i).seq

theorem descent (a : I → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (one : ∀ i : S, i = g) (hi : Independent fun i => (a i).seq)
    (P : Poly I) (l : Short h P) (d : 0 < P.totalDegree) :
    ∃ (a' : I → Weight S M b D) (P' : Poly I) (Q j : ℕ),
      Independent (fun i => (a' i).seq) ∧ P' ≠ 0 ∧ P'.totalDegree+1 = P.totalDegree ∧
      Short (P.totalDegree*M) P' ∧ j < Q ∧ Q ≤ g.val*(h+1)*M*g.val^(b*(D+1)) ∧
      eval (series a') P' = sect Q j
        ((1-PowerSeries.X^(Q*M))^P.totalDegree * eval (series a) P) := by
  obtain ⟨s,j,_,_,ub,hj,jq,nz,van⟩ := top_section a hs norm g one hi P l d
  let k := s+b*(D+1)
  let L := g.val^k
  let A : PowerSeries K := 1-PowerSeries.X^(L*M)
  let F := C (A^P.totalDegree) * move (rest a L) P
  let a' := fun i => (a i).extract (fun _ => k)
  have hn : Nonempty I := by
    obtain ⟨_,i,_⟩ := leading_derivative P d
    exact ⟨i⟩
  have hm := (a (Classical.choice hn)).indexPos
  have E : dil (S := S) (fun _ => k) = L := by
    unfold dil
    apply Finset.prod_eq_single_of_mem g (Finset.mem_univ _)
    intro i _ ne
    exact (ne (one i)).elim
  have ind : Independent fun i => (a' i).seq := by
    have H : (fun i => (a' i).seq) = fun i n => (a i).seq (g.val^k*n) := by
      funext i n
      rw [show (a' i).seq n = _ from (a i).extract_seq hs _ n,E]
    rw [H]
    exact extract_independent a hs g one k hm hi
  have deg : slice L j F ≠ 0 ∧ (slice L j F).totalDegree + 1 = P.totalDegree := by
    apply degree_exact
    · obtain ⟨m,eq,v⟩ := nz
      refine ⟨m,eq,?_⟩
      unfold F; rw [slice_coeff,coeff_C_mul]
      exact v
    intro m le
    unfold F; rw [slice_coeff,coeff_C_mul]
    exact van m le
  refine ⟨a',slice L j F,L,j,ind,deg.1,deg.2,?_,jq,?_,?_⟩
  · apply slice_short hj _ _ (Nat.zero_lt_of_lt jq)
    apply cleared _ A low_factor _ P l
    intro i n hn
    rw [mul_comm]
    exact clear_period (cut_period (a i) hs g one k) hn
  · unfold L k
    rw [pow_add]
    exact Nat.mul_le_mul_right _ ub
  · unfold F; rw [slice_eval jq,map_mul,eval_C,move_eval]
    have V : (fun i => rest a L i + PowerSeries.expand L (Nat.ne_of_gt (Nat.zero_lt_of_lt jq)) (series a' i)) =
        series a := by
      funext i
      exact (split_series (a i) hs g one k).symm
    rw [V]

theorem witness_mul {f u : PowerSeries K} {n : ℕ} (h : PowerSeries.coeff n (u*f) ≠ 0) :
    ∃ k, k ≤ n ∧ PowerSeries.coeff k f ≠ 0 := by
  by_contra! H
  apply h
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (H (n-i) (Nat.sub_le _ _))

omit [Fintype I] in
theorem base_case (P : Poly I) (l : Short h P) (nz : P ≠ 0) (z : P.totalDegree = 0)
    (v : I → PowerSeries K) : ∃ n, PowerSeries.coeff n (eval v P) ≠ 0 ∧ n+1 ≤ h+1 := by
  classical
  have E : P = C (P.coeff 0) := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_C]
    split
    · rename_i e; rw [e]
    · rename_i e
      apply coeff_eq_zero_of_totalDegree_lt
      rw [z,← Finsupp.degree_apply]
      exact Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m).mp (Ne.symm e))
  have p : P.coeff 0 ≠ 0 := fun h0 => nz (E.trans (by rw [h0,map_zero]))
  rw [E,eval_C]
  by_contra! H
  apply p
  apply PowerSeries.ext
  intro n
  rw [map_zero (PowerSeries.coeff n (R := K))]
  by_cases k : h < n
  · exact l 0 n k
  by_contra bad
  have := H n bad
  omega

def cost (g b D M d : ℕ) := g*M*g^(b*(D+1))*(d*M+1)

theorem one_base (hs : Bases S) (norm : Normal S M e) (g : S) (one : ∀ i : S, i = g)
    (hm : 0 < M) (d : ℕ) (a : I → Weight S M b D)
    (hi : Independent fun i => (a i).seq)
    (P : Poly I) (l : Short h P) (nz : P ≠ 0) (deg : P.totalDegree ≤ d) :
    ∃ n, PowerSeries.coeff n (eval (series a) P) ≠ 0 ∧
      n+1 ≤ (h+1) * cost g.val b D M d ^ d := by
  have gp := hs.gt g
  have cpos (k : ℕ) : 0 < cost g.val b D M k := by unfold cost; positivity
  induction d generalizing h a P with
  | zero =>
    simpa using base_case P l nz (by omega) (series a)
  | succ d ih =>
    by_cases z : P.totalDegree = 0
    · obtain ⟨n,u,v⟩ := base_case P l nz z (series a)
      exact ⟨n,u,v.trans (Nat.le_mul_of_pos_right _ (pow_pos (cpos _) _))⟩
    obtain ⟨a',P',q,j,ind,p,eq,lo,jq,ub,E⟩ :=
      descent a hs norm g one hi P l (by omega)
    obtain ⟨n,ne,bound⟩ := ih a' ind P' lo p (by omega)
    rw [E,sect_coeff] at ne
    obtain ⟨k,le,nk⟩ := witness_mul ne
    refine ⟨k,nk,?_⟩
    have mono : cost g.val b D M d ≤ cost g.val b D M (d+1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ d)) _)
    calc
      k+1 ≤ q*(n+1) := by rw [Nat.mul_succ]; omega
      _ ≤ (g.val*(h+1)*M*g.val^(b*(D+1))) *
        (((d+1)*M+1)*cost g.val b D M (d+1)^d) :=
          Nat.mul_le_mul ub (bound.trans (Nat.mul_le_mul
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ deg) _) (Nat.pow_le_pow_left mono _)))
      _ = _ := by rw [pow_succ (cost _ _ _ _ _) d]; unfold cost; ring
end I6B
