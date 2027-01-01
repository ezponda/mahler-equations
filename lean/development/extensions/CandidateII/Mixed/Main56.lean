import CandidateII.Mixed.JointTower
import CandidateII.Mixed.AllPlaces

/-!
# Lemma `mixed:transport` and Theorem `mixed:weights` without interface

`joint_tower_independence` proves the joint independence at every level, at a place where the
arithmetic criterion holds; `transport_complex` and `transport_finite` are Lemma `mixed:transport`
(Article II, Lemma 5.12) at an infinite and at a finite place, and `mixed_weights_complex` and
`mixed_weights_finite` are Theorem `mixed:weights` (Article II, Theorem 5.6) at these places. No
conditional interface remains.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II107 II108

variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K]
variable {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))
variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[l] L] {C : Type} [Field C]
  [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
  [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]

section Place
variable (Ω : Type) [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]

/-- The joint independence at every level, at a place where the arithmetic criterion holds. -/
theorem joint_tower_independence (conv : PlaceConverges Ω)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) (σ : E →+* Ω) u Z,
      II180.LocalCriterion q a σ u Z) (j : K →+* L) (α : K) :
    JointTowerIndependenceHypothesis t N Ω C L j α := by
  intro hq hql test ha hz nodes F sol r E H
  obtain ⟨w⟩ := II155.setup C hq
  exact joint_independent E F conv criterion sol ha hz (activeOfTests t j test nodes) hq hql
    (fun T J => joint_uniform_contact (C := C) t j N F hq hql test w nodes sol E T J)

/-- Lemma `mixed:transport` at such a place. -/
theorem transport_of_criterion (conv : PlaceConverges Ω)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) (σ : E →+* Ω) u Z,
      II180.LocalCriterion q a σ u Z) (j : K →+* L) : TransportHypothesis t Ω C L j := by
  intro N α hq hql test ha hz nodes F sol piv r E
  have h := joint_tower_independence t N (C := C) Ω conv criterion j α hq hql test ha hz nodes F sol r E 0
  have inj : Function.Injective (Sum.map (id : ChainIndex q r → ChainIndex q r)
      (fun u : Index q G N => (⟨u, piv u.val.1⟩ : GoodAt t N α 0))) :=
    Sum.map_injective.mpr ⟨Function.injective_id, fun _ _ h => congrArg Subtype.val h⟩
  have h2 := h.comp _ inj
  rw [Sum.elim_comp_map] at h2
  exact h2

end Place

section Archimedean
variable [Algebra K ℂ]

/-- **Lemma `mixed:transport`** (Article II, Lemma 5.12) at an infinite place. -/
theorem transport_complex (j : K →+* L) : TransportHypothesis t ℂ C L j :=
  transport_of_criterion t ℂ converges_complex (fun E _ _ a σ u Z => criterion_complex E a σ u Z) j

/-- **Theorem `mixed:weights`** (Article II, Theorem 5.6) at an infinite place. -/
theorem mixed_weights_complex [∀ i, Nonempty (G i)] (j : K →+* L) (α : K) : Theorem56 t N ℂ C L j α :=
  theorem56_complex t N j α (transport_complex t j)

end Archimedean

section Finite
variable {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]

include p in
/-- **Lemma `mixed:transport`** (Article II, Lemma 5.12) at a finite place. -/
theorem transport_finite (j : K →+* L) : TransportHypothesis t Ω C L j :=
  transport_of_criterion t Ω (converges_finite (p := p))
    (fun _ _ _ a σ u Z => II180.criterion (r := p) a σ u Z) j

include p in
/-- **Theorem `mixed:weights`** (Article II, Theorem 5.6) at a finite place. -/
theorem mixed_weights_finite [∀ i, Nonempty (G i)] (j : K →+* L) (α : K) : Theorem56 t N Ω C L j α :=
  theorem56_finite (p := p) t N j α (transport_finite (p := p) t j)

end Finite

end CandidateII.Mixed
