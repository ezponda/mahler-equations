import ArticleOne.I4BaseRank
noncomputable section
namespace I4Base
open ArticleI MvPolynomial
open scoped Classical
variable {I : Type}

def back (d : I → ℕ) (p : I → I) (a b : I → K) (i : I) : MvPolynomial I K :=
  if h : d (p i) < d i then
    C (a i)⁻¹ * (X i - C (b i) * back d p a b (p i))
  else C (a i)⁻¹ * X i
termination_by d i

set_option maxHeartbeats 800000 in
theorem triangular (d : I → ℕ) (p : I → I) (a b : I → K) (nz : ∀ i, a i ≠ 0)
    {y z : I → ℂ} (ind : AlgebraicIndependent K y)
    (e : ∀ i, z i = embed (a i) * y i +
      if d (p i) < d i then embed (b i) * y (p i) else 0) : AlgebraicIndependent K z := by
  let F (i : I) : MvPolynomial I K := C (a i) * X i +
    if d (p i) < d i then C (b i) * X (p i) else 0
  have inv : (aeval (back d p a b)).comp (aeval F) = AlgHom.id K (MvPolynomial I K) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,AlgHom.id_apply]
    unfold F
    rw [map_add,map_mul,aeval_C,algebraMap_eq,aeval_X,back]
    by_cases h : d (p i) < d i
    · rw [dite_eq_left h,ite_eq_left h,map_mul,aeval_C,algebraMap_eq,aeval_X,← mul_assoc,← map_mul,
        mul_inv_cancel₀ (nz i),map_one,one_mul,sub_add_cancel]
    · rw [dite_eq_right h,ite_eq_right h,map_zero,add_zero,← mul_assoc,← map_mul,
        mul_inv_cancel₀ (nz i),map_one,one_mul]
  have eq : (aeval y : MvPolynomial I K →ₐ[K] ℂ).comp (aeval F) = aeval z := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,e]
    unfold F
    split <;> simp [embed]
  apply algebraicIndependent_iff.mpr
  intro P hp
  rw [← eq,AlgHom.comp_apply] at hp
  have zero := algebraicIndependent_iff.mp ind _ hp
  have t := DFunLike.congr_fun inv P
  rw [AlgHom.comp_apply,zero,map_zero,AlgHom.id_apply] at t
  exact t.symm
end I4Base
