import ArticleOne.BTransform
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {h : ℕ}

def lin (u : I → J → K) (i : I) : Poly J :=
  ∑ j, C (PowerSeries.C (u i j)) * X j

omit [Fintype I] in
theorem lin_deg (u : I → J → K) (i : I) : (lin u i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,totalDegree_X]

omit [Fintype I] in
theorem matrix_inverse (B : Module.Basis J K (I → K)) :
    ∃ v : I → J → K, ∀ i k, ∑ j, v i j * B j k = if k = i then 1 else 0 := by
  let f (i : I) := fun k : I => if k = i then (1 : K) else 0
  refine ⟨fun i j => B.repr (f i) j,?_⟩
  intro i k
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (B.sum_repr (f i)) k

theorem lin_inverse (u : J → I → K) (v : I → J → K)
    (inv : ∀ i k, ∑ j, v i j * u j k = if k = i then 1 else 0) :
    Function.LeftInverse (bind₁ (lin u)) (bind₁ (lin v)) := by
  intro P
  rw [bind₁_bind₁]
  have E : (fun i => bind₁ (lin u) (lin v i)) = X := by
    funext i
    unfold lin
    simp only [map_sum,map_mul,bind₁_C_right,bind₁_X_right,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc,← map_mul,← Finset.sum_mul,← map_sum,inv]
    simp
  rw [E,bind₁_X_left]
  rfl

omit [Fintype I] in
theorem short_sum {α : Type} (s : Finset α) (f : α → Poly I)
    (l : ∀ i ∈ s, Short h (f i)) : Short h (∑ i ∈ s, f i) := by
  intro m n hn
  rw [coeff_sum,map_sum]
  exact Finset.sum_eq_zero fun i hi => l i hi _ _ hn

omit [Fintype I] in
theorem short_linear (v : I → J → K) {P : Poly J} (l : Short h P) (i : I) :
    Short h (P * lin v i) := by
  rw [lin,Finset.mul_sum]
  apply short_sum
  intro j _
  rw [show P * (C (PowerSeries.C (v i j))*X j) = C (PowerSeries.C (v i j)) * (P*X j)
    by ring]
  intro s n hn
  rw [coeff_C_mul,PowerSeries.coeff_C_mul,coeff_mul_X']
  split
  · rw [l _ n hn,mul_zero]
  · rw [map_zero,mul_zero]

omit [Fintype I] in
theorem short_bind (v : I → J → K) {P : Poly I} (l : Short h P) :
    Short h (bind₁ (lin v) P) := by
  rw [P.as_sum,map_sum]
  apply short_sum
  intro s hs
  have H : Short h (monomial s (P.coeff s)) := by
    intro m
    rw [coeff_monomial]
    split
    · exact l s
    · exact low_zero
  have aux : ∀ (u : I →₀ ℕ) (a : PowerSeries K), Short h (monomial u a) →
      Short h (bind₁ (lin v) (monomial u a)) := by
    intro u a
    apply induction_on_monomial (motive := fun R : Poly I => Short h R → Short h (bind₁ (lin v) R))
    · intro a p
      rw [bind₁_C_right]
      intro m
      have l0 := p 0
      rw [coeff_C,ite_eq_left rfl] at l0
      rw [coeff_C]; split
      · exact l0
      exact low_zero
    intro R i ih p
    rw [map_mul,bind₁_X_right]
    apply short_linear
    apply ih
    intro m
    have := p (m+Finsupp.single i 1)
    rwa [coeff_mul_X] at this
  exact aux _ _ H

theorem basis_change {S : Alphabet} {M b D : ℕ} (a : I → Weight S M b D)
    (hm : 0 < M) (hb : 0 < b) (B : Module.Basis J K (I → K))
    (P : Poly I) (l : Short h P) (nz : P ≠ 0) :
    ∃ Q : Poly J, Q ≠ 0 ∧ Short h Q ∧ Q.totalDegree ≤ P.totalDegree ∧
      eval (series fun j => combine a hm hb (B j)) Q = eval (series a) P := by
  obtain ⟨v,inv⟩ := matrix_inverse B
  have inj := (lin_inverse B v inv).injective
  refine ⟨bind₁ (lin v) P,(inj.ne nz).trans_eq (map_zero _),short_bind v l,
    bind_degree P _ (lin_deg v),?_⟩
  let w := series fun j => combine a hm hb (B j)
  have E (i : I) : eval w (lin v i) = series a i := by
    apply PowerSeries.ext
    intro n
    rw [lin,map_sum,map_sum]
    simp only [map_mul,eval_C,eval_X,PowerSeries.coeff_C_mul,w,series,PowerSeries.coeff_mk,
      combine_seq,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc,← Finset.sum_mul,inv]
    simp
  change eval w _ = _
  clear inj l nz
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,bind₁_X_right,E,map_mul,eval_X]
end I6B
