import ArticleOne.BRoots
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype J] {m : ℕ} {α : K}

def fiber (r : K) := map (σ := J) (Polynomial.evalRingHom r)

omit [Fintype J] in
theorem short_injective (hm : 0 < m) (ha : α ≠ 0) (V : MvPolynomial J (Polynomial K))
    (short : ∀ s, (V.coeff s).natDegree < m)
    (z : ∀ r : K, r^m = α → fiber r V = 0) : V = 0 := by
  apply MvPolynomial.ext
  intro s
  rw [AddMonoidAlgebra.coeff_zero]
  apply root_test hm ha _ (short s)
  intro r hr
  have E := congrArg (fun P : MvPolynomial J K => P.coeff s) (z r hr)
  simpa [fiber,MvPolynomial.coeff_map] using E

omit [Fintype J] in
theorem product_injective (hm : 0 < m) (ha : α ≠ 0) (W V : MvPolynomial J (Polynomial K))
    (nz : ∀ r : K, r^m = α → fiber r W ≠ 0)
    (short : ∀ s, (V.coeff s).natDegree < m)
    (z : ∀ r : K, r^m = α → fiber r (W*V) = 0) : V = 0 := by
  apply short_injective hm ha V short
  intro r hr
  have E := z r hr
  rw [map_mul] at E
  exact (mul_eq_zero.mp E).resolve_left (nz r hr)

theorem affine_fibers (hm : 0 < m) (ha : InDisc α) (W V : MvPolynomial J (Polynomial K))
    (A : I → J → K) (li : LinearIndependent K A) (b : K → I → K)
    {P : MvPolynomial I K} (hp : P ≠ 0) (u : ℕ) {d L : ℕ} (hd : 0 < d) (hl : 0 < L)
    (spec : ∀ r : K, r^m = α →
      fiber r W = C (((d : K)*(1-r^L))^u) * bind₁ (affine A (b r)) P)
    (short : ∀ s, (V.coeff s).natDegree < m)
    (z : ∀ r : K, r^m = α → fiber r (W*V) = 0) : V = 0 := by
  refine product_injective hm ha.1 W V ?_ short z
  intro r hr
  rw [spec r hr]
  exact affine_nonzero A _ li hp (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
    (q_nonzero (root_disc hm ha hr) hl)) u
end I6B
