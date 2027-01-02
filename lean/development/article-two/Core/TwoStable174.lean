import Core.Two174
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

namespace II174
open II155
variable {C : Type} [Field C] {q : ℕ}

/-- The stable-extension conclusion of an earlier form of Lemma 2.2, for one base.
The two memberships encode equality of the fields. The root-of-unity
identity follows from the power and substitution identities. -/
def StableTwo (w : Setup C q) (m : ℕ) (hm : 0 < m) : Prop :=
  ∀ f : O C, (letI := (rho w m hm).toAlgebra
              f ∈ IntermediateField.adjoin (RatFunc C) ({w.σ f} : Set (O C))) →
  ∃ (e : ℕ) (ξ : C) (τ : RatFunc C →+* O C), 0 < e ∧ Nat.Coprime e q ∧
    (∀ c, τ (RatFunc.C c) = w.world.c c) ∧ (τ RatFunc.X)^e = w.world.x^m ∧
    w.σ (τ RatFunc.X) = w.world.c ξ * (τ RatFunc.X)^q ∧ f ∈ Set.range τ ∧
    (letI := (rho w m hm).toAlgebra
     τ RatFunc.X ∈ IntermediateField.adjoin (RatFunc C) ({f} : Set (O C)))

end II174
