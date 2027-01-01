import Core.Main204
import CandidateII.Mixed.Lemma512

/-!
# Theorem `mixed:weights` at every place

The printed theorem holds at a place `v` of a number field `E`, finite or
infinite, with values in `ℂ_v`. The formal Main Theorem exists in the two forms
of the stable development: `II204.main204` (values in `ℂ`, any embedding of `K`)
and `II204.finite204` (values in a complete ultrametric normed field `Ω` over
`ℚ_[p]`, any prime `p`, for instance `ℂ_p`). Both have the place-generic shape
`II181.Main`, and `theorem56_of_transport` turns each into Theorem
`mixed:weights` at that place, from Lemma `mixed:transport` at the same place, taken
here as the hypothesis `TransportHypothesis`. `Main56` proves that hypothesis and states
the theorems without it (`mixed_weights_complex`, `mixed_weights_finite`).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II106

variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K]
variable {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))
variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[l] L] {C : Type} [Field C]
  [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
  [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]

section Archimedean

variable [Algebra K ℂ]

/-- The complex Main Theorem `II204.main204` in the place-generic form
`II181.Main` (the two value maps agree by definition). -/
theorem main_complex (j : K →+* L) (α : K) : II181.Main t N ℂ C L j α :=
  II204.main204 t N j α

/-- Theorem `mixed:weights` at an infinite place (values in `ℂ`), conditional on
`TransportHypothesis` at that place. Unconditional: `mixed_weights_complex`. -/
theorem theorem56_complex (j : K →+* L) (α : K) (hT : TransportHypothesis t ℂ C L j) :
    Theorem56 t N ℂ C L j α :=
  theorem56_of_transport t ℂ N j α (main_complex t N j α) hT

end Archimedean

section Finite

variable {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]

include p in
/-- Theorem `mixed:weights` at a finite place (values in a complete ultrametric
normed field over `ℚ_[p]`), from `II204.finite204`, conditional on
`TransportHypothesis` at that place. Unconditional: `mixed_weights_finite`. -/
theorem theorem56_finite (j : K →+* L) (α : K) (hT : TransportHypothesis t Ω C L j) :
    Theorem56 t N Ω C L j α :=
  theorem56_of_transport t Ω N j α (II204.finite204 (p := p) t N j α) hT

end Finite

end CandidateII.Mixed
