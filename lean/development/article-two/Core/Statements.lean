import Core.MahlerII.Reuse.Generators
import Core.MahlerII.Spec.Vertex
import Mathlib.Analysis.Complex.Basic

/-!
Interfaces for the affine transport at the end of §4.5.
An index of the family is a coordinate (block, node, relative label, orders).
Values and the specialized recurrence enter through separate arguments.
-/
namespace II105
open MvPolynomial
open scoped Matrix

/-- All indices are relative to the indicated orbit level. The same index type
is used at every level. -/
def Pivot {B : Type*} (q : ℕ) (letters : B → Finset ℕ)
    (vertex : B → ℕ → Prop) (a : B → ℕ → ℂ → ℂ)
    (α : ℂ) (h : ℕ) : Prop :=
  ∀ b : B, ∀ i : ℕ, ∃ d ∈ letters b, vertex b d ∧
    ∀ n : ℕ, 0 < n → Nat.Coprime n q → a b d (α^(q^(h+i)*n)) ≠ 0

def RankFormula {I J : Type*} [Fintype I] [Fintype J]
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M : Matrix I J K) (b : I → K) (u : I → L) : Prop :=
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) = M.rank ∧
  RingHom.ker (aeval (R := K) u) =
    Ideal.span {p | ∃ coeff : I → K, M.transpose *ᵥ coeff = 0 ∧
      p = ∑ i, C (coeff i) * (X i - C (b i))}

def AffineFormula {I J : Type*} [Fintype I] [Fintype J]
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M : Matrix I J K) (b : I → K) (u : I → L) (ξ : J → L) : Prop :=
  ∀ i, u i = algebraMap K L (b i) + ∑ j, algebraMap K L (M i j) * ξ j

/-- A position in the exact finite expansion. Coordinates at the same
terminal index share the same variable through the embedding into C. -/
def TerminalFormula {I C : Type*} [Fintype I]
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (value : ℕ → C → L) (u : I → L) (H : ℕ) : Prop :=
  ∃ (m : ℕ) (e : Fin m ↪ C) (b : I → K) (M : Matrix I (Fin m) K),
    AffineFormula M b u (value H ∘ e)

/-- Conditional boundary at the start of the final paragraph of §4.5.
Finite marginal rank is asserted for each actual affine expression at
a terminal depth that satisfies the full pivot condition. -/
def TerminalConclusion {I C : Type*} [Fintype I]
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (pivot : ℕ → Prop) (value : ℕ → C → L) (u : I → L)
    (levels : I → ℕ) : Prop :=
  (∃ H, (∀ i, levels i ≤ H) ∧ pivot H) ∧
  ∀ H, (∀ i, levels i ≤ H) → pivot H →
    TerminalFormula (K := K) value u H ∧
    ∀ (m : ℕ) (e : Fin m ↪ C) (b : I → K) (M : Matrix I (Fin m) K),
      AffineFormula M b u (value H ∘ e) → RankFormula M b u

end II105
