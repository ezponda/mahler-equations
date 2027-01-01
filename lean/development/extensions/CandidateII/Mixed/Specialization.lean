import CandidateII.Mixed.JointSpread
import CandidateII.Mixed.AllPlaces

/-!
# Theorem `mixed:weights` with joint genericity discharged

`JointGenericity` collects the conclusion of Lemma `mixed:gluing` for all completed rectangles of the
variable blocks and all lists of constant equations; `joint_genericity_of_tests` proves it from the
three residual tests.

`SpecializationHypothesis` is an intermediate form: the passage from joint genericity of
the reduced coordinates to the independence of the values (transport of a relation, heights, joint
contact, coefficient bounds, Proposition `core:criterion`). It is Lemma `mixed:transport` with the
genericity available as a premise. Since that premise is proved, the interface has the same logical
strength as `TransportHypothesis`. The theorems of this file are conditional on it and are not used
in the final proof, `CandidateII.Mixed.Main56`, which has no such hypothesis.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II108 II150 II153 II155 II156 II161 II154 II159 II162 II157 MvPolynomial

section Genericity
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] {I : Type} {G : I → Type}

/-- The conclusion of Lemma `mixed:gluing` for every completed rectangle over the node set `N` and
every list of constant equations. -/
def JointGenericity (t : Data l q I G) (𝕜 : Type) [Field 𝕜] [Algebra (ZMod l) 𝕜] (j : K →+* L)
    (N : I → Set (K × K)) (hq : 2 ≤ q) : Prop :=
  ∀ (w : Setup 𝕜 q) (T : Tags N G) (J : ℕ) (d : Pair l j T J) (a : Model t d), Coherent hq a →
  ∀ (m M : ℕ) (u : Fin m → Index q G N) (g : Grid t j u M J) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim), Represents g a gp r →
  ∀ (r' : ℕ) (Es : Fin r' → ConstEq l q),
    Function.Injective (eval₂Hom (inc 𝕜) (Sum.elim (point g.columns w.world)
      (fun k : CKey (CSite l q) r' => (constTuple j hq Es w k.1).coeff k.2)))

variable (t : Data l q I G) (𝕜 : Type) [Field 𝕜] [Algebra (ZMod l) 𝕜] [CharP 𝕜 l] [IsAlgClosed 𝕜]
  [Algebra.IsAlgebraic (ZMod l) 𝕜] (j : K →+* L) (N : I → Set (K × K))

/-- **Lemma `mixed:gluing` from the residual tests** (Proposition `loc:criterion`, stable
`II174.prop21`, supplies (K1)--(K3)). -/
theorem joint_genericity_of_tests (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : II106.tests 𝕜 t) :
    JointGenericity t 𝕜 j N hq :=
  fun w _ _ _ a co _ _ _ g gp r rep _ Es =>
    joint_actual_generic g a gp r rep w hq Es (II174.prop21 t hq cop test w) cop co

end Genericity

section Interface
variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K]
variable {I : Type} {G : I → Type} (t : Data l q I G)
variable (Ω : Type) [NormedField Ω] [Algebra K Ω]

/-- **Intermediate form of Lemma `mixed:transport`, with Lemma `mixed:gluing` discharged.** The
hypotheses and the conclusion are those of `TransportHypothesis`; the additional premise is the
joint genericity of the reduced Witt coordinates, which `joint_genericity_of_tests` proves. -/
def SpecializationHypothesis (C L : Type) [Field C] [Algebra (ZMod l) C] [NormedField L]
    [NormedAlgebra ℚ_[l] L] (j : K →+* L) : Prop :=
  ∀ (N : I → Set (K × K)) (α : K) (hq : 2 ≤ q), Nat.Coprime q l → II106.tests C t →
  0 < ‖algebraMap K Ω α‖ → ‖algebraMap K Ω α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  JointGenericity t C j N hq →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  (∀ b, pivot t N α 0 b) →
  ∀ (r : ℕ) (E : Fin r → ConstEq l q),
    AlgebraicIndependent K (Sum.elim (chainValue Ω q (chainSymbols E) α 0 : ChainIndex q r → Ω)
      (II181.valAt (q := q) N Ω α F 0))

variable {C L : Type} [Field C] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C]
  [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]

theorem transport_of_specialization (j : K →+* L) (h : SpecializationHypothesis t Ω C L j) :
    TransportHypothesis t Ω C L j :=
  fun N α hq cop test h0 h1 nodes => h N α hq cop test h0 h1 nodes
    (joint_genericity_of_tests t C j N hq cop test)

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
  (N : I → Set (K × K))

/-- Theorem `mixed:weights` at an infinite place, conditional on `SpecializationHypothesis`
only. -/
theorem theorem56_complex_of_specialization [Algebra K ℂ] (j : K →+* L) (α : K)
    (h : SpecializationHypothesis t ℂ C L j) : Theorem56 t N ℂ C L j α :=
  theorem56_complex t N j α (transport_of_specialization t ℂ j h)

variable {Ω} [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]

include p in
/-- Theorem `mixed:weights` at a finite place, conditional on `SpecializationHypothesis`
only. -/
theorem theorem56_finite_of_specialization (j : K →+* L) (α : K)
    (h : SpecializationHypothesis t Ω C L j) : Theorem56 t N Ω C L j α :=
  theorem56_finite (p := p) t N j α (transport_of_specialization t Ω j h)

end Interface

end CandidateII.Mixed
