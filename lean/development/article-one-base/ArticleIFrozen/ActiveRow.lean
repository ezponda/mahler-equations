import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic

/-! Full row span detects a nonzero column of formal derivatives in Section 11.1. -/

namespace ArticleI.R2D1

open scoped BigOperators

/-- The derivatives need not take any particular values at the specialization
point. For a fixed finite set of row labels this is an identity of polynomials. -/
theorem activeDerivativeRow {ι J : Type*} [Fintype ι] (column : ι → J)
    (P : MvPolynomial J ℚ) (rows : Set (ι → ℚ))
    (span : Submodule.span ℚ rows = ⊤)
    (active : ∃ i, MvPolynomial.pderiv (column i) P ≠ 0) :
    ∃ r ∈ rows, ∑ i, r i • MvPolynomial.pderiv (column i) P ≠ 0 := by
  classical
  let evalRow : (ι → ℚ) →ₗ[ℚ] MvPolynomial J ℚ :=
    { toFun := fun r => ∑ i, r i • MvPolynomial.pderiv (column i) P
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp [smul_smul, Finset.smul_sum] }
  by_contra! none
  have h : Submodule.span ℚ rows ≤ LinearMap.ker evalRow :=
    Submodule.span_le.mpr fun r hr => LinearMap.mem_ker.mpr (none r hr)
  obtain ⟨i, hi⟩ := active
  have v : evalRow (Pi.single i (1 : ℚ)) = 0 :=
    LinearMap.mem_ker.mp (h (by rw [span]; exact Submodule.mem_top))
  exact hi (by simpa [evalRow, Pi.single_apply, Finset.sum_ite_eq'] using v)

/-- In the displaced terms in the proof of Lemma 12.1 the seed is read at `b*u-c`.
If `p` divides the conductor and `b`, the affine argument seen modulo the
conductor depends only on `u` modulo `f/p`. The value function may include
the extension by zero outside the units. -/
theorem displacedResidue {L : Type*} {p f : ℕ} (hf : p ∣ f) {b : ℤ} (hb : (p : ℤ) ∣ b)
    (ψ : ZMod f → L) (c u v : ℤ) (same : u ≡ v [ZMOD (↑(f / p) : ℤ)]) :
    ψ ((b * u - c : ℤ) : ZMod f) = ψ ((b * v - c : ℤ) : ZMod f) := by
  have divides : (f : ℤ) ∣ b * (↑(f / p) : ℤ) := by
    obtain ⟨k, hk⟩ := hb
    refine ⟨k, ?_⟩
    calc
      b * (↑(f / p) : ℤ) = (p : ℤ) * (↑(f / p) : ℤ) * k := by rw [hk, mul_right_comm]
      _ = (f : ℤ) * k := by rw [← Nat.cast_mul, Nat.mul_div_cancel' hf]
  have enlarged := same.mul_left' (c := b)
  have reduced := (enlarged.of_dvd divides).sub_right c
  exact congrArg ψ ((ZMod.intCast_eq_intCast_iff _ _ f).mpr reduced)

end ArticleI.R2D1
