import trust.LogLink
import trust.CutLib
import CandidateI.SparsePlaceCorollary

/-!
# Theorem A(3) and Corollary 14.4 at every contracting place on input (b)

Agent LM2's `CandidateI.SparsePlace.{thirdAtFinitePlace, thirdAtPlace, thirdAtPlaceVarying,
seedAtPlace, seedAtEmbedding, measureAtPlace}` apply the theorems `...OfRealQ` to
`Port103.realQ`, so their closures reach the Matveev development. In those proofs the statement
`I4ExternalInputs.MatveevRealQ` is used only through `CandidateI.SparsePlace.primeLogs`, that is
through `I4Base.AllPrimeLogs` (Baker's bound for every finite set of primes, in the form
`LogInput S`). Here:

* `logsOfBaker`: `I4Base.AllPrimeLogs` from `CandidateTrust.BakerInterface`
  (`CandidateTrust.LogLink.logInput_of_baker`);
* `thirdAtNorm_logs`, `finite_logs`, `place_logs`, `measure_logs`: the theorems
  `thirdAtNormOfRealQ`, `finiteOfRealQ`, `placeOfRealQ`, `measureOfRealQ` with the hypothesis
  `I4Base.AllPrimeLogs` in place of `MatveevRealQ` (same proofs);
* `..._of_baker`: the six theorems above with the same statements, CONDITIONAL on
  `BakerInterface`.

The `run_meta` block fails unless the union of the closures of the `..._of_baker` theorems contains
no constant of the subspace provider and none of the Matveev library, and each uses only the
standard axioms.
-/

set_option autoImplicit false

noncomputable section

namespace CandidateTrust.SparsePlaceInputs

open ArticleI ArticleI.Manuscript I4Dispersa I4Base.Reduction I4Base.Descent I4Contacto Finset
  NumberField CandidateI.SparsePlace
open I4Descenso.Specialization (RankAndIdeal rankAndIdealSub)
open scoped Classical

/-- Input (b) for every finite set of primes, from `BakerInterface`. -/
theorem logsOfBaker (baker : CandidateTrust.BakerInterface) : I4Base.AllPrimeLogs :=
  fun _ hs => CandidateTrust.LogLink.logInput_of_baker baker hs

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

/-- `thirdAtNormOfRealQ` with `AllPrimeLogs` as the hypothesis. -/
theorem thirdAtNorm_logs (logs : I4Base.AllPrimeLogs) {F : Type} [NormedField F]
    [CompleteSpace F] {φ : K →+* F} (ln : CandidateI.Thin.Final.LocalNorm φ) (hs : PrimeSet S)
    (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    RankAndIdeal φ f α (values51 φ α f) :=
  rankAndIdealSub φ f (fun i => ⟨S, I4Base.solution (sol i)⟩) α lt
    fun _ _ a _ li => independentAt logs hs ln nz lt (f ∘ a) (fun j => sol (a j)) li

/-- `finiteOfRealQ` with `AllPrimeLogs` as the hypothesis. -/
theorem finite_logs (logs : I4Base.AllPrimeLogs) {E : Type} [Field E] [NumberField E]
    (hs : PrimeSet S) (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (v : FinitePlace E)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    RankAndIdeal φ f α (values51 φ α f) :=
  finitePowerRankAndIdeal v φ α f (thirdAtNorm_logs logs
    (CandidateI.Thin.Final.localNorm_finite v φ) hs sol nz (finitePowerContracting v φ lt))

/-- `placeOfRealQ` with `AllPrimeLogs` as the hypothesis. -/
theorem place_logs (logs : I4Base.AllPrimeLogs) {E : Type} [Field E] [NumberField E]
    (hs : PrimeSet S) (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    RankAndIdeal φ f α (values51 φ α f) := by
  rcases v with v | v
  · change K →+* ℂ at φ
    exact thirdAtNorm_logs logs (CandidateI.Thin.Final.localNorm_complex φ) hs sol nz lt
  · exact finite_logs logs hs sol v φ nz lt

/-- **Theorem A(3) at a finite contracting place**, CONDITIONAL on `BakerInterface`: the statement
of `CandidateI.SparsePlace.thirdAtFinitePlace`. -/
theorem thirdAtFinitePlace_of_baker (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.SparsePlace.thirdAtFinitePlace := by
  intro S I _ f α E _ _ hs sol v φ nz lt
  exact ⟨CandidateI.Places.absolute hs (fun i => I4Base.solution (sol i)) φ lt,
    finite_logs (logsOfBaker baker) hs sol v φ nz lt,
    I4Base.PrintedFace.functionalDegree hs fun i => I4Base.solution (sol i)⟩

/-- **Theorem A(3) at every contracting place**, CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.SparsePlace.thirdAtPlace`. -/
theorem thirdAtPlace_of_baker (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.SparsePlace.thirdAtPlace := by
  intro S I _ f α E _ _ hs sol v φ nz lt
  exact ⟨CandidateI.Places.absolute hs (fun i => I4Base.solution (sol i)) φ lt,
    place_logs (logsOfBaker baker) hs sol v φ nz lt,
    I4Base.PrintedFace.functionalDegree hs fun i => I4Base.solution (sol i)⟩

/-- **Theorem A(3) as printed, at every contracting place**, CONDITIONAL on `BakerInterface`: the
statement of `CandidateI.SparsePlace.thirdAtPlaceVarying`. -/
theorem thirdAtPlaceVarying_of_baker (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.SparsePlace.thirdAtPlaceVarying := by
  intro I _ f α E _ _ sol v φ nz lt
  obtain ⟨T, ht, s⟩ := commonPolynomial sol
  exact thirdAtPlace_of_baker baker ht s v φ nz lt

/-- **Corollary 14.4 (`sp:finite`), rank and ideal**, CONDITIONAL on `BakerInterface`: the
statement of `CandidateI.SparsePlace.seedAtPlace`. -/
theorem seedAtPlace_of_baker (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.SparsePlace.seedAtPlace := by
  intro S I _ E₁ _ _ hs B reg v φ α nz lt β
  exact seedOfRankAndIdeal hs B reg lt β
    (place_logs (logsOfBaker baker) hs (fun i => pureSolution hs (reg i)) v φ nz lt)

/-- The same at every embedding `σ : ℚ̄ → ℂ`, CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.SparsePlace.seedAtEmbedding`. -/
theorem seedAtEmbedding_of_baker (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.SparsePlace.seedAtEmbedding := by
  intro S I _ hs B reg σ α nz lt β
  exact seedOfRankAndIdeal hs B reg lt β (thirdAtNorm_logs (logsOfBaker baker)
    (CandidateI.Thin.Final.localNorm_complex σ) hs (fun i => pureSolution hs (reg i)) nz lt)

/-- `measureOfRealQ` with `AllPrimeLogs` as the hypothesis. -/
theorem measure_logs (logs : I4Base.AllPrimeLogs) {E₁ : Type} [Field E₁] [NumberField E₁]
    (hs : PrimeSet S) (v : I4Descenso.Place E₁) (φ : K →+* I4Descenso.evaluationField v)
    (E : IntermediateField ℚ K) [NumberField E] (B : I → MvPowerSeries S E)
    (reg : ∀ i, ∃ N D : MvPolynomial S E, D.coeff 0 = 1 ∧ (D : MvPowerSeries S E) * B i = N)
    (ind : IndependentClasses B) {α : E} (nz : α ≠ 0) (lt : ‖φ (α : K)‖ < 1) (β : I → E) :
    PlaceMeasure (φ.comp (algebraMap E K)) (xi B (φ.comp (algebraMap E K)) α β) := by
  rcases v with v | v
  · change K →+* ℂ at φ
    exact (houseMeasure hs (logs S hs)
      (localAt_of_localNorm (CandidateI.Thin.Final.localNorm_complex φ) E) B reg ind nz lt β).place
      (RingEquiv.refl ℂ) le_rfl (fun x D h => by simpa using h)
  · have m := (houseMeasure hs (logs S hs)
      (localAt_of_localNorm (CandidateI.Thin.Final.localNorm_finite v φ) E) B reg ind nz
      (finitePowerContracting v φ lt) β).place (WithAbs.equiv (finitePowerAbs v))
      (by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E₁))
      (fun x D h => finitePowerExpBound v x D h)
    rw [xi_normalized] at m
    exact m

/-- **Corollary 14.4 (`sp:finite`), the bound (sp:measure)**, CONDITIONAL on `BakerInterface`: the
statement of `CandidateI.SparsePlace.measureAtPlace`. -/
theorem measureAtPlace_of_baker (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.SparsePlace.measureAtPlace := by
  intro S I _ E₁ _ _ hs v φ E _ B reg ind α nz lt β
  exact measure_logs (logsOfBaker baker) hs v φ E B reg ind nz lt β

end CandidateTrust.SparsePlaceInputs

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateTrust.SparsePlaceInputs.thirdAtFinitePlace_of_baker,
      ``CandidateTrust.SparsePlaceInputs.thirdAtPlace_of_baker,
      ``CandidateTrust.SparsePlaceInputs.thirdAtPlaceVarying_of_baker,
      ``CandidateTrust.SparsePlaceInputs.seedAtPlace_of_baker,
      ``CandidateTrust.SparsePlaceInputs.seedAtEmbedding_of_baker,
      ``CandidateTrust.SparsePlaceInputs.measureAtPlace_of_baker]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"SPARSEPLACEINPUTS closures free of the provider and of Matveev (union {size}); standard axioms"

/-! Report (as in `trust.LD3Check`): for each of LM2's theorems and each version above, whether its
closure reaches the subspace provider and the Matveev library. Fails unless only the standard axioms are used. -/
open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let names := #[``CandidateI.SparsePlace.thirdAtFinitePlace, ``CandidateI.SparsePlace.thirdAtPlace,
    ``CandidateI.SparsePlace.thirdAtPlaceVarying, ``CandidateI.SparsePlace.seedAtPlace,
    ``CandidateI.SparsePlace.seedAtEmbedding, ``CandidateI.SparsePlace.measureAtPlace,
    ``CandidateTrust.SparsePlaceInputs.thirdAtFinitePlace_of_baker,
    ``CandidateTrust.SparsePlaceInputs.thirdAtPlace_of_baker,
    ``CandidateTrust.SparsePlaceInputs.thirdAtPlaceVarying_of_baker,
    ``CandidateTrust.SparsePlaceInputs.seedAtPlace_of_baker,
    ``CandidateTrust.SparsePlaceInputs.seedAtEmbedding_of_baker,
    ``CandidateTrust.SparsePlaceInputs.measureAtPlace_of_baker]
  let provNames : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic]
  let provMods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let matNames : List Name := [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  let matMods : List Name := [`Matveev]
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let cl := unionClosure env #[n]
    let inMods (ms : List Name) : Bool := cl.toList.any fun c =>
      match moduleOf? env c with
      | some m => ms.any (·.isPrefixOf m)
      | none => false
    let prov := provNames.any cl.contains || inMods provMods
    let mat := matNames.any cl.contains || inMods matMods
    let axs ← collectAxioms n
    let nonstd := axs.toList.filter fun a => !std.contains a
    unless nonstd.isEmpty do throwError "LD3CHECK {n} uses the non-standard {nonstd}"
    logInfo m!"LD3CHECK {n} closure={cl.size} provider={prov} matveev={mat}"
