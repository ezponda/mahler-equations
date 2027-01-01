import ArticleOne.I4ContactoBasisTransfer
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
open ArticleI Finset Real NumberField Module
open scoped Classical
namespace I4Contacto
noncomputable section
variable (L : Type) [Field L] [NumberField L]
abbrev IB (L : Type) [Field L] [NumberField L] := Free.ChooseBasisIndex ℤ (𝓞 L)
theorem coordinateHouse :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : L, IsIntegral ℤ x → ∀ A : ℝ, 0 ≤ A →
      (∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ A) →
      ∃ c : IB L → ℤ, (∀ i, |(c i:ℝ)| ≤ C*A) ∧ x = ∑ i, (c i:L)*integralBasis L i := by
  let T := fun i : IB L => LinearMap.toContinuousLinearMap ((canonicalEmbedding.latticeBasis L).coord i)
  let C := ∑ i, ‖T i‖
  refine ⟨C,sum_nonneg (fun i _ => (T i).opNorm_nonneg),?_⟩
  intro x hx A pa h
  let y : 𝓞 L := ⟨x,hx⟩
  let c := (RingOfIntegers.basis L).repr y
  have rep (i) : (integralBasis L).repr x i = (c i:ℚ) := by
    change (integralBasis L).repr (algebraMap (𝓞 L) L y) i = _
    rw [NumberField.integralBasis_repr_apply]
    simp [c]
  refine ⟨c,?_,?_⟩
  · intro i
    have low : ‖canonicalEmbedding L x‖ ≤ A :=
      (pi_norm_le_iff_of_nonneg pa).mpr fun σ => h (RingHom.equivRatAlgHom L ℂ σ)
    have bd : ‖T i‖ ≤ C := single_le_sum (f:=fun i => ‖T i‖) (fun i _ => (T i).opNorm_nonneg) (mem_univ i)
    have r := ((T i).le_opNorm (canonicalEmbedding L x)).trans
      (mul_le_mul bd low (norm_nonneg _) (by unfold C; positivity))
    change ‖(canonicalEmbedding.latticeBasis L).coord i (canonicalEmbedding L x)‖ ≤ _ at r
    rw [Basis.coord_apply,canonicalEmbedding.integralBasis_repr_apply,rep] at r
    simpa using r
  · conv_lhs => rw [← (integralBasis L).sum_repr x]
    apply sum_congr rfl
    intro i _
    rw [rep]
    simp [Algebra.smul_def]
