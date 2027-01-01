import RayOrbitFunctions
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-! The everywhere regular coefficient ring and the stable relation
ideal of §8.1 of Adamczewski--Faverjon. The evaluation points are actual
orbit points. The matrix entries may subsequently be supplied by the
iterated Mahler systems. -/
namespace ArticleI.Manuscript
open Filter

/-- Polynomials that are nonzero at every point in the full orbit. -/
def orbitDenominators {F I U : Type} [Field F] (emb : F →+* ℂ) (points : U → I → ℂ) :
    Submonoid (MvPolynomial I F) where
  carrier := {P | ∀ u, MvPolynomial.eval₂ emb (points u) P ≠ 0}
  one_mem' := fun u => by simp
  mul_mem' {P Q} hp hq := fun u => by
    change MvPolynomial.eval₂Hom emb (points u) (P*Q) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (hp u) (hq u)

abbrev OrbitRegularRing {F I U : Type} [Field F] (emb : F →+* ℂ) (points : U → I → ℂ) :=
  Localization (orbitDenominators emb points)

noncomputable def orbitRegularValue {F I U : Type} [Field F]
    (emb : F →+* ℂ) (points : U → I → ℂ) (u : U) : OrbitRegularRing emb points →+* ℂ :=
  IsLocalization.lift (M := orbitDenominators emb points) (g := MvPolynomial.eval₂Hom emb (points u))
    (fun P => isUnit_iff_ne_zero.mpr (P.property u))

@[simp] theorem orbitRegularValue_polynomial {F I U : Type} [Field F]
    (emb : F →+* ℂ) (points : U → I → ℂ) (u : U) (P : MvPolynomial I F) :
    orbitRegularValue emb points u (algebraMap _ _ P) =
      MvPolynomial.eval₂ emb (points u) P := IsLocalization.lift_eq _ _

noncomputable def orbitRelationIdeal {A J : Type} [CommRing A] (ev : ℕ → A →+* ℂ)
    (matrix : ℕ → J → ℂ) (Z : Set ℕ) : Ideal (MvPolynomial J A) :=
  ⨅ t : Z, RingHom.ker (MvPolynomial.eval₂Hom (ev t) (matrix t))

theorem mem_orbitRelationIdeal {A J : Type} [CommRing A] (ev : ℕ → A →+* ℂ)
    (matrix : ℕ → J → ℂ) (Z : Set ℕ) (P : MvPolynomial J A) :
    P ∈ orbitRelationIdeal ev matrix Z ↔
      ∀ t ∈ Z, MvPolynomial.eval₂Hom (ev t) (matrix t) P = 0 := by
  simp [orbitRelationIdeal, RingHom.mem_ker]

theorem orbitRelationIdeal_radical {A J : Type} [CommRing A] (ev : ℕ → A →+* ℂ)
    (matrix : ℕ → J → ℂ) (Z : Set ℕ) :
    (orbitRelationIdeal ev matrix Z).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt _ (by decide : 1 < (2 : ℕ))]
  intro P hp
  apply (mem_orbitRelationIdeal ev matrix Z P).mpr
  intro t ht
  have zero := (mem_orbitRelationIdeal ev matrix Z (P^2)).mp hp t ht
  rw [map_pow] at zero
  by_contra hn
  exact pow_ne_zero _ hn zero

/-- An interval formulation of piecewise syndeticity. On arbitrarily
long intervals there is a uniform forward bound on the next visit. -/
def RayPiecewiseSyndetic (Z : Set ℕ) : Prop :=
  ∃ B : ℕ, ∀ L : ℕ, ∃ a : ℕ, ∀ n : ℕ, a ≤ n → n ≤ a+L →
    ∃ t ∈ Z, n ≤ t ∧ t ≤ n+B

theorem rayPiecewiseSyndetic_univ : RayPiecewiseSyndetic Set.univ := by
  exact ⟨0, fun L => ⟨0, fun n _ _ => ⟨n, Set.mem_univ _, le_rfl, by simp⟩⟩⟩

theorem RayPiecewiseSyndetic.tail {Z : Set ℕ} (h : RayPiecewiseSyndetic Z) (N : ℕ) :
    RayPiecewiseSyndetic {t ∈ Z | N ≤ t} := by
  obtain ⟨B, many⟩ := h
  refine ⟨B, ?_⟩
  intro L
  obtain ⟨a, span⟩ := many (N+L)
  refine ⟨a+N, ?_⟩
  intro n lb ub
  obtain ⟨t, hZ, nt, upper⟩ := span n (by omega) (by omega)
  exact ⟨t, ⟨hZ, by omega⟩, nt, upper⟩

/-- Maximality of the ideal gives stability under every piecewise
syndetic restriction of the chosen set. -/
theorem exists_stableOrbitRelationIdeal {A J : Type} [CommRing A] [IsNoetherianRing A]
    [Finite J] (ev : ℕ → A →+* ℂ) (matrix : ℕ → J → ℂ) :
    ∃ Z, RayPiecewiseSyndetic Z ∧
      ∀ Y ⊆ Z, RayPiecewiseSyndetic Y → orbitRelationIdeal ev matrix Y = orbitRelationIdeal ev matrix Z := by
  classical
  let candidates := {L : Ideal (MvPolynomial J A) |
    ∃ Z, RayPiecewiseSyndetic Z ∧ L = orbitRelationIdeal ev matrix Z}
  have someIdeal : candidates.Nonempty := ⟨_, Set.univ, rayPiecewiseSyndetic_univ, rfl⟩
  have wf : WellFounded ((· > ·) : Ideal (MvPolynomial J A) → Ideal (MvPolynomial J A) → Prop) :=
    wellFounded_gt
  obtain ⟨L, ⟨Z, hz, rfl⟩, maximal⟩ := wf.has_min candidates someIdeal
  refine ⟨Z, hz, ?_⟩
  intro Y subset large
  have le : orbitRelationIdeal ev matrix Z ≤ orbitRelationIdeal ev matrix Y := by
    intro P hP
    exact (mem_orbitRelationIdeal ev matrix Y P).mpr fun t ht =>
      (mem_orbitRelationIdeal ev matrix Z P).mp hP t (subset ht)
  by_contra ne
  exact maximal _ ⟨Y, large, rfl⟩ (lt_of_le_of_ne le (Ne.symm ne))

/-- Once a piecewise syndetic set has a stable relation ideal, a factor
that is eventually nonzero can be cancelled in its evaluations. -/
theorem orbitRelationIdeal_cancelEventually {A J : Type} [CommRing A]
    (ev : ℕ → A →+* ℂ) (matrix : ℕ → J → ℂ) {Z : Set ℕ} (hz : RayPiecewiseSyndetic Z)
    (stable : ∀ Y ⊆ Z, RayPiecewiseSyndetic Y →
      orbitRelationIdeal ev matrix Y = orbitRelationIdeal ev matrix Z)
    (P Q : MvPolynomial J A)
    (nonzero : ∀ᶠ t : ℕ in atTop, MvPolynomial.eval₂Hom (ev t) (matrix t) P ≠ 0)
    (mulMember : P * Q ∈ orbitRelationIdeal ev matrix Z) :
    Q ∈ orbitRelationIdeal ev matrix Z := by
  obtain ⟨N, above⟩ := eventually_atTop.mp nonzero
  let Y := {t ∈ Z | N ≤ t}
  rw [← stable Y (fun _ ht => ht.1) (hz.tail N)]
  apply (mem_orbitRelationIdeal ev matrix Y Q).mpr
  intro t ht
  have eq := (mem_orbitRelationIdeal ev matrix Z (P * Q)).mp mulMember t ht.1
  rw [map_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (above t ht.2)

/-- The coefficient cancellation applies to the actual full scalar
ray orbit and its synchronized index sequence. -/
theorem scalarRayRelationIdeal_cancelPolynomial (subspace : RationalPadicSubspaceTheorem)
    {I J : Type} [Fintype I] [Nonempty I] [Finite J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℝ) (bp : 0 < b) (bl : b < 1)
    (matrix : ℕ → J → ℂ) (D : MvPolynomial I ℂ) (dn : D ≠ 0) :
    let points (s : I → ℕ) (i : I) := (b : ℂ) ^ (q i ^ s i)
    let coeff (t : ℕ) := orbitRegularValue (RingHom.id ℂ) points (fun i => k i t)
    ∃ Z, RayPiecewiseSyndetic Z ∧
      ∀ P : MvPolynomial J (OrbitRegularRing (RingHom.id ℂ) points),
        MvPolynomial.C (algebraMap _ _ D) * P ∈ orbitRelationIdeal coeff matrix Z →
        P ∈ orbitRelationIdeal coeff matrix Z := by
  let points (s : I → ℕ) (i : I) := (b : ℂ) ^ (q i ^ s i)
  let coeff (t : ℕ) := orbitRegularValue (RingHom.id ℂ) points (fun i => k i t)
  obtain ⟨Z, hz, stab⟩ := exists_stableOrbitRelationIdeal coeff matrix
  refine ⟨Z, hz, fun P member => ?_⟩
  refine orbitRelationIdeal_cancelEventually coeff matrix hz stab _ _ ?_ member
  filter_upwards [rayPolynomialEventuallyNonzero subspace q hq independent k E error b bp bl D dn]
    with t ht
  simp only [MvPolynomial.eval₂Hom_C, coeff, orbitRegularValue_polynomial, points]
  exact ht

end ArticleI.Manuscript
