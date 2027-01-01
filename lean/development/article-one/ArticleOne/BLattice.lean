import Mathlib.LinearAlgebra.FreeModule.PID
import ArticleOne.BIntRelation
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
structure Lattice (α : K) where
  b : ℕ
  pos : 0 < b
  e : ℕ
  w : Fin e → K
  li : LinearIndependent ℚ w
  unit : Fin e → ℤ
  one : ∑ i, (unit i : K)*w i = 1
  mat : Fin e → Fin e → ℤ
  mul : ∀ j, ∑ i, (mat j i : K)*w i = (b : K)*α*w j

theorem integral_scale (α : K) : ∃ b : ℕ, 0 < b ∧ IsIntegral ℤ ((b : K)*α) := by
  have H : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨z,nz,h⟩ := H.exists_integral_multiple
  refine ⟨z.natAbs,Int.natAbs_pos.mpr nz,?_⟩
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rw [zsmul_eq_mul] at h
  rcases le_total 0 z with p | n
  · rwa [abs_of_nonneg p]
  rw [abs_of_nonpos n,Int.cast_neg,neg_mul]
  exact h.neg

theorem lattice_exists (α : K) : Nonempty (Lattice α) := by
  obtain ⟨b,p,h⟩ := integral_scale α
  let R := Algebra.adjoin ℤ ({(b : K)*α} : Set K)
  have : Module.Finite ℤ R := Algebra.finite_adjoin_simple_of_isIntegral h
  let B := Module.finBasis ℤ R
  let w := fun i => (B i : K)
  let a : R := ⟨(b : K)*α,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have E (x : R) : ∑ i, (B.repr x i : K)*w i = (x : K) := by
    simpa [w,zsmul_eq_mul] using congrArg (fun y : R => (y : K)) (B.sum_repr x)
  refine ⟨⟨b,p,_,w,?_,B.repr 1,E 1,fun j => B.repr (a*B j),fun j => E _⟩⟩
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  exact B.linearIndependent.map' R.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
end I6B
