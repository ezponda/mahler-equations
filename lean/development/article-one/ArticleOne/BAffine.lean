import ArticleOne.BCard
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype J]

def affine (A : I → J → K) (b : I → K) (i : I) : MvPolynomial J K :=
  C (b i) + ∑ j, C (A i j) * X j

theorem affine_inj (A : I → J → K) (b : I → K) (li : LinearIndependent K A) :
    Function.Injective (bind₁ (affine A b)) := by
  obtain ⟨L,hL⟩ := (Finsupp.linearCombination K A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr li)
  let F : (J → K) →ₗ[K] MvPolynomial I K :=
    (Finsupp.linearCombination K (fun i => (X i : MvPolynomial I K) - C (b i))).comp L
  have E (i : I) : F (A i) = X i - C (b i) := by
    have H := DFunLike.congr_fun hL (Finsupp.single i 1)
    simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at H
    simp [F,H]
  let w : J → MvPolynomial I K := fun j => F (Pi.single j 1)
  have W : (fun i => bind₁ w (affine A b i)) = X := by
    funext i
    have Q : ∑ j, A i j • (Pi.single j 1 : J → K) = A i := by
      funext j; simp [Pi.single_apply]
    have R := congrArg F Q
    simp only [map_sum,map_smul,E,smul_eq_C_mul] at R
    simp only [affine,map_add,map_sum,map_mul,bind₁_C_right,bind₁_X_right,w,R]
    ring
  have inv : Function.LeftInverse (bind₁ w) (bind₁ (affine A b)) := by
    intro P
    rw [bind₁_bind₁,W,bind₁_X_left]
    rfl
  exact inv.injective

theorem affine_nonzero (A : I → J → K) (b : I → K) (li : LinearIndependent K A)
    {P : MvPolynomial I K} (hp : P ≠ 0) {q : K} (hq : q ≠ 0) (u : ℕ) :
    C (q^u) * bind₁ (affine A b) P ≠ 0 := by
  apply mul_ne_zero
  · exact C_ne_zero.mpr (pow_ne_zero _ hq)
  exact fun h => hp (affine_inj A b li (h.trans (map_zero _).symm))
end I6B
