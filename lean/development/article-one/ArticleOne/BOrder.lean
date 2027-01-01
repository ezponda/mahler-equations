import ArticleOne.BSingle
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {S : Alphabet} {M b D h d : ℕ} {I : Type} [Fintype I]

def includeZ : Polynomial K →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom

theorem single_order (hs : Bases S) (g : S) (one : ∀ i : S, i = g) (hm : 0 < M)
    (a : I → Weight S M b D) (hi : Independent fun i => (a i).seq)
    (U : MvPolynomial I (Polynomial K)) (nz : U ≠ 0)
    (height : ∀ m, (U.coeff m).natDegree ≤ h) (deg : U.totalDegree ≤ d) :
    1 + (eval (series a) (MvPolynomial.map includeZ U)).order ≤
    (↑((h+1) * cost g.val b D (M * prodBase S ^ Nat.log 2 M) d ^ d) : ℕ∞) := by
  obtain ⟨L,r,hl,dv,norm,_,ub⟩ := normalize hs hm
  let a' := fun i => (a i).refineMod hl
  have E : (fun i => (a' i).seq) = fun i => (a i).seq :=
    funext fun i => (a i).refine_seq hl dv
  have hi' : Independent fun i => (a' i).seq := by rw [E]; exact hi
  let P := MvPolynomial.map includeZ U
  have z : P ≠ 0 := (map_injective includeZ (Polynomial.coe_injective K)).ne
    nz |>.trans_eq (map_zero _)
  have short : Short h P := by
    intro m n hn
    unfold P
    rw [coeff_map]
    change PowerSeries.coeff n ((U.coeff m : Polynomial K) : PowerSeries K) = _
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((height m).trans_lt hn)
  have dp : P.totalDegree ≤ d := by
    apply Finset.sup_le
    intro m mem
    apply le_trans _ deg
    apply le_totalDegree (s := m)
    apply mem_support_iff.mpr
    intro z
    apply mem_support_iff.mp mem
    unfold P
    rw [coeff_map,z,map_zero]
  obtain ⟨n,k,t⟩ := one_base hs norm g one hl d a' hi' P short z dp
  have ee : series a' = series a := by
    funext i
    exact congrArg PowerSeries.mk (congrFun E i)
  rw [ee] at k
  have mono : cost g.val b D L d ≤ cost g.val b D (M * prodBase S ^ Nat.log 2 M) d :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ub))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ub) _)
  rw [add_comm]
  apply le_trans (add_le_add_left (PowerSeries.order_le _ k) 1)
  exact_mod_cast t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mono d))

theorem empty_list [IsEmpty S] (a : I → Weight S M b D)
    (hi : Independent fun i => (a i).seq) : IsEmpty I := by
  classical
  refine ⟨fun i => ?_⟩
  have p : Periodic (a i).seq := by
    refine ⟨M,(a i).indexPos,?_⟩
    intro n m hn hm eq
    rw [(a i).at_pos hn,(a i).at_pos hm,(a i).residue eq,
      show (ν n : S → ℕ) = ν m from Subsingleton.elim _ _]
  have z := hi (fun j => if i = j then 1 else 0) (by simpa using p) i
  simp at z
end I6B
