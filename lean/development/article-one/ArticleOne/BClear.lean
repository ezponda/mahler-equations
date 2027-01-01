import ArticleOne.BTop
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {I : Type} {h k T : ℕ}

theorem low_zero : Low h 0 := fun _ _ => map_zero _

theorem Low.mul {f g : PowerSeries K} (l : Low h f) (r : Low k g) : Low (h+k) (f*g) := by
  intro n hn
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_eq_zero
  intro i _
  by_cases z : h < i
  · exact mul_eq_zero_of_left (l _ z) _
  exact mul_eq_zero_of_right _ (r (n-i) (by omega))

theorem Low.add {f g : PowerSeries K} (l : Low h f) (r : Low h g) : Low h (f+g) := by
  intro n hn
  rw [map_add,l _ hn,r _ hn,add_zero]

theorem low_factor : Low T (1-PowerSeries.X^T) := by
  intro n hn
  rw [map_sub,PowerSeries.coeff_one,PowerSeries.coeff_X_pow,ite_eq_right (by omega),
    ite_eq_right (by omega),sub_zero]

theorem Short.scalar {P : Poly I} (p : Short h P) {f : PowerSeries K} (l : Low k f) :
    Short (h+k) (C f * P) := by
  intro m
  rw [coeff_C_mul,mul_comm]
  exact (p m).mul l

theorem cleared_monomial (v : I → PowerSeries K) (A : PowerSeries K)
    (l : Low T A) (L : ∀ i, Low T (A*v i)) (s : I →₀ ℕ) (a : PowerSeries K) :
    ∀ d, (monomial s a).totalDegree ≤ d → Short h (monomial s a) →
      Short (h+d*T) (C (A^d) * move v (monomial s a)) := by
  classical
  apply induction_on_monomial (motive := fun P : Poly I =>
    ∀ d, P.totalDegree ≤ d → Short h P → Short (h+d*T) (C (A^d) * move v P))
  · intro x d _ p
    have pow (r : ℕ) : Low (r*T) (A^r) := by
      induction r with
      | zero =>
        intro n hn
        rw [pow_zero,PowerSeries.coeff_one,ite_eq_right (by omega)]
      | succ r ih =>
        rw [pow_succ,Nat.succ_mul]
        exact ih.mul l
    rw [move,bind₁_C_right]
    exact p.scalar (pow d)
  intro P i ih d le p
  by_cases z : P = 0
  · subst P; simp only [zero_mul,map_zero,mul_zero]
    intro m; simpa using (low_zero (h := h+d*T))
  rw [totalDegree_mul_of_isDomain z (X_ne_zero _),totalDegree_X] at le
  cases d with
  | zero => omega
  | succ d =>
    have u : Short h P := by
      intro m
      have t := p (m+Finsupp.single i 1)
      rwa [coeff_mul_X] at t
    let B := C (A^d) * move v P
    have b : Short (h+d*T) B := ih d (by omega) u
    have E : C (A^(d+1)) * move v (P * X i) = (C A * B)*X i + C (A*v i)*B := by
      unfold B move
      rw [pow_succ,map_mul,map_mul,bind₁_X_right,map_mul]
      ring
    rw [E,Nat.succ_mul,← add_assoc]
    intro m
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    apply Low.add _ ((b.scalar (L i)) m)
    rw [coeff_mul_X']
    split
    · exact (b.scalar l) _
    · exact low_zero

theorem cleared (v : I → PowerSeries K) (A : PowerSeries K)
    (l : Low T A) (L : ∀ i, Low T (A*v i)) (P : Poly I) (p : Short h P) :
    Short (h+P.totalDegree*T) (C (A^P.totalDegree) * move v P) := by
  classical
  have E := congrArg (move v) P.as_sum
  rw [map_sum] at E
  rw [E,Finset.mul_sum]
  intro m n hn
  rw [coeff_sum,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have q : Short h (monomial s (P.coeff s)) := by
    intro t
    rw [coeff_monomial]
    split
    · exact p s
    · exact low_zero
  have u : (monomial s (P.coeff s)).totalDegree ≤ P.totalDegree :=
    (totalDegree_monomial_le _ _).trans (le_totalDegree hs)
  exact cleared_monomial v A l L _ _ _ u q m n hn
end I6B
