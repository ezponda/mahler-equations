import trust.CutSubspace
import trust.PowersLink
import trust.Thin92
import CandidateI.ShiftsPrinted
import CandidateI.NamedCompositions
import CandidateI.PascalMultinomial
import CandidateI.PascalTriple

/-!
# The printed-hypothesis theorems of round 388 on the inputs of Section 3

For every new declaration of round 388 (agent LD) whose closure reaches the subspace provider or
the Matveev port, a version whose only external hypotheses are the named interfaces
`CandidateTrust.EvertseInterface` (input (a), Evertse's corollary) and
`CandidateTrust.BakerInterface` (input (b), Baker's bound in the form of `I4Dispersa.External.Logs`):

* input (a): `paircones_of_evertse`, `strictLocal_of_evertse`, `shifts_of_evertse`,
  `paircones_full_of_evertse`;
* input (b): `firstpowers_iota_of_baker`, `pascalTwoThirds_of_baker`,
  `pascal_two_thirds_printed_of_baker`, `triples_transcendental_of_baker`;
* inputs (a) and (b): `liftdegree_of_inputs`, `homlift_of_inputs` (through
  `sublists_of_inputs`).

The proofs are those of the provider versions, with the provider-dependent stable lemma replaced
by its conditional version from the cut projects: `CandidateTrust.Evertse.*` and
`CandidateTrust.Cut3.*` (`trust.CutSubspace`), `CandidateTrust.Baker.*` (`trust.CutMatveev`),
`CandidateTrust.PowersLink.thirdAtEmbedding_of_baker`.

The `run_meta` block fails unless the union of the closures of these theorems, of
`CandidateTrust.Thin92.thin_of_evertse`, `CandidateI.Thin.Final.thin_ac_proved` and
`CandidateI.Thin.Final.thin_of_ev` contains no constant of the subspace provider (names
`w546447.w765667`, `Check103.*`, `I4Descenso.arithmetic`; modules `P.*`, `Q.*`,
`Statements.EffectiveSubspaceProved`) and none of the Matveev library (names
`Matveev.matveev_real`, `Matveev.matveev`, `Port103.provider`, `Port103.realQ`; modules
`Matveev.*`), and each uses only the standard axioms.

All theorems here are CONDITIONAL on the named interfaces.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Base I4Contacto Real Filter
open scoped Classical Polynomial

namespace CandidateTrust.PrintedInputs

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series}

/-- **Theorem 6.3, values**, CONDITIONAL on `EvertseInterface`: the statement of
`CandidateI.PairconesPrinted.paircones_printed`. -/
theorem paircones_of_evertse (ev : CandidateTrust.EvertseInterface) (hs : PrimeSet S) {α : K}
    (hx : InDisc α) {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, CandidateI.PairconesPrinted.PrintedLimit (CandidateI.FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p) :
    Specializes f α := by
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  have e : operatorSupport (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd) =
      CandidateI.FacePrinted.PrintedSupport B :=
    funext fun t => propext (CandidateI.PairconesPrinted.operatorSupport_iff hs B D N one hDN sym cnd t)
  have cov' : Effective.LimitCover
      (operatorSupport (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd)) b := by
    rw [e]
    exact CandidateI.PairconesPrinted.limitCover_of_printed hs cov
  exact CandidateTrust.Evertse.I4Contacto.Run102.pairconesComplex ev
    (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd) pb le strict cov' hx

/-- **Theorem 8.1, strict cover**, CONDITIONAL on `EvertseInterface`: the statement of
`CandidateI.PairconesPrinted.strictLocal_printed`. -/
theorem strictLocal_of_evertse (ev : CandidateTrust.EvertseInterface) {E : Type} [Field E]
    [NumberField E] (hs : PrimeSet S)
    {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, CandidateI.PairconesPrinted.PrintedLimit (CandidateI.FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ Effective.StrictLocalBound φ f α := by
  have sol := CandidateI.FacePrinted.solutions_of_symbols hs B reg sym
  refine ⟨fun i => ⟨hasValues51 hs sol φ lt i,
    I4Descenso.Specialization.converges φ (sol i) (φ α) lt⟩, ?_⟩
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  have e : operatorSupport (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd) =
      CandidateI.FacePrinted.PrintedSupport B :=
    funext fun t => propext (CandidateI.PairconesPrinted.operatorSupport_iff hs B D N one hDN sym cnd t)
  have cov' : Effective.LimitCover
      (operatorSupport (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd)) b := by
    rw [e]
    exact CandidateI.PairconesPrinted.limitCover_of_printed hs cov
  exact CandidateTrust.Evertse.I4Contacto.Effective.strictLocalAtPlace ev
    (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd) pb le strict cov' v φ nz lt

/-- **Theorem 6.3, (shifts) with `H = exp M`**, CONDITIONAL on `EvertseInterface`: the statement
of `CandidateI.ShiftsPrinted.shifts_printed`, with the supply
`CandidateTrust.Cut3.I4Contacto.Effective.strictSupply` (Evertse's corollary in place of the
subspace theorem). -/
theorem shifts_of_evertse (ev : CandidateTrust.EvertseInterface) (hs : PrimeSet S) {L : Labels}
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, CandidateI.PairconesPrinted.PrintedLimit (CandidateI.FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p) (d J : ℕ) :
    ∀ᶠ M : ℕ in atTop, CandidateI.ShiftsPrinted.PrintedShifts S
      (CandidateI.FacePrinted.PrintedSupport B) d J
      (Effective.density (3 ^ Fintype.card ι)) (exp M) M (M ^ 2) := by
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  have e : operatorSupport (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd) =
      CandidateI.FacePrinted.PrintedSupport B :=
    funext fun t => propext (CandidateI.PairconesPrinted.operatorSupport_iff hs B D N one hDN sym cnd t)
  have cov' : Effective.LimitCover
      (operatorSupport (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd)) b := by
    rw [e]
    exact CandidateI.PairconesPrinted.limitCover_of_printed hs cov
  exact CandidateI.ShiftsPrinted.shifts_of_pack hs B sym cnd one hDN d J
    (CandidateTrust.Cut3.I4Contacto.Effective.strictSupply
      (CandidateI.PairconesPrinted.family hs B D N one hDN sym cnd) ev pb le strict cov' d J)

/-- **Theorem 6.3 as printed**, CONDITIONAL on `EvertseInterface`: the statement of
`CandidateI.ShiftsPrinted.paircones_full`. -/
theorem paircones_full_of_evertse (ev : CandidateTrust.EvertseInterface) (hs : PrimeSet S)
    {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, CandidateI.PairconesPrinted.PrintedLimit (CandidateI.FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p) :
    (∀ d J : ℕ, ∀ᶠ M : ℕ in atTop, CandidateI.ShiftsPrinted.PrintedShifts S
      (CandidateI.FacePrinted.PrintedSupport B) d J
      (Effective.density (3 ^ Fintype.card ι)) (exp M) M (M ^ 2)) ∧
    ∀ α : K, InDisc α → Specializes f α :=
  ⟨fun d J => shifts_of_evertse ev hs B reg sym cnd pb le strict cov d J,
    fun _ hx => paircones_of_evertse ev hs hx B reg sym cnd pb le strict cov⟩

/-- **Corollary 16.2, case iota**, CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.NamedCompositions.firstpowers_iota_closed`. -/
theorem firstpowers_iota_of_baker (baker : CandidateTrust.BakerInterface) {Λ : Labels} :
    type_of% (@CandidateI.PowersCases.firstpowers_iota S Λ
      (CandidateTrust.PowersLink.thirdAtEmbedding_of_baker baker)) :=
  @CandidateI.PowersCases.firstpowers_iota S Λ
    (CandidateTrust.PowersLink.thirdAtEmbedding_of_baker baker)

/-- **`G_{2,3,5}(2/3)` is transcendental**, CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.NamedCompositions.pascalTwoThirds`. -/
theorem pascalTwoThirds_of_baker (baker : CandidateTrust.BakerInterface) :
    Transcendental K (germ (I4Dispersa.sparsePascalSeries I4Dispersa.threePrimes) (embed (2/3))) :=
  CandidateTrust.Baker.StableI.Closed.sparsePascalAtTwoThirds baker

/-- **Theorem 14.1, the example as printed** (the sum of the displayed multinomial series at
`2/3` is transcendental), CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.PascalMultinomial.pascal_two_thirds_printed`. -/
theorem pascal_two_thirds_printed_of_baker (baker : CandidateTrust.BakerInterface) :
    Transcendental K (∑' e : I4Dispersa.threePrimes.val →₀ ℕ,
      (Nat.multinomial Finset.univ e : ℂ) * (2/3 : ℂ) ^ index I4Dispersa.threePrimes.val e) := by
  rw [CandidateI.PascalMultinomial.pascal_two_thirds_series.tsum_eq]
  exact pascalTwoThirds_of_baker baker

/-- **Theorem 14.1, the example as printed, indexed by triples**, CONDITIONAL on
`BakerInterface`: the statement of `CandidateI.PascalTriple.triples_transcendental`. -/
theorem triples_transcendental_of_baker (baker : CandidateTrust.BakerInterface) :
    Transcendental K (∑' t : ℕ × ℕ × ℕ,
      (((t.1 + t.2.1 + t.2.2).factorial / (t.1.factorial * t.2.1.factorial * t.2.2.factorial) : ℕ) : ℂ) *
        (2/3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2)) := by
  rw [CandidateI.PascalTriple.pascal_two_thirds_triples.tsum_eq]
  exact pascalTwoThirds_of_baker baker

omit [Fintype I] in
/-- Under a hypothesis of Theorem A as printed, every finite sublist specializes, CONDITIONAL on
`EvertseInterface` ((mark): `CandidateTrust.Evertse.I4Base.markedAtPoint`) and `BakerInterface`
(polynomial right-hand sides: `I4Base.varyingPolynomial` with
`CandidateTrust.Baker.Port103.third`); two directions need no input. -/
theorem sublists_of_inputs (ev : CandidateTrust.EvertseInterface)
    (baker : CandidateTrust.BakerInterface) (f : I → Series) [Fintype I]
    (hf : ∀ i, ∃ S, SolutionOn S (f i)) {a : K} (ha : InDisc a)
    (h : CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
      ∀ i, ∃ S, PolynomialSolution S (f i)) :
    CandidateI.Lifts.SublistsSpecialize f a := by
  rcases h with two | ⟨e, mark⟩ | poly
  · exact CandidateI.Lifts.sublistsSpecialize_of_two two ha
  · intro J _ b
    obtain ⟨S, sol⟩ := CandidateI.NamedCompositions.common f hf
    exact CandidateTrust.Evertse.I4Base.markedAtPoint ev a e mark S J (f ∘ b) (fun j => sol (b j))
  · intro J _ b
    exact (varyingPolynomial (CandidateTrust.Baker.Port103.third baker) ha (f ∘ b)
      (fun j => poly (b j))).1

/-- **Corollary 2.5**, CONDITIONAL on `EvertseInterface` and `BakerInterface`: the statement of
`CandidateI.NamedCompositions.liftdegree_printed` (the Theorem thin case still through the named
interface `CandidateI.Lifts.SublistsSpecialize`). -/
theorem liftdegree_of_inputs (ev : CandidateTrust.EvertseInterface)
    (baker : CandidateTrust.BakerInterface) (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), (CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
        (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ CandidateI.Lifts.SublistsSpecialize f a) →
        B.LiftsAt a ha := by
  obtain ⟨J, inst, B, h⟩ := CandidateI.Lifts.liftdegree_of_sublists f hf
  refine ⟨J, inst, B, fun a ha hyp => h a ha ?_⟩
  rcases hyp with two | mark | poly | sub
  · exact sublists_of_inputs ev baker f hf ha (Or.inl two)
  · exact sublists_of_inputs ev baker f hf ha (Or.inr (Or.inl mark))
  · exact sublists_of_inputs ev baker f hf ha (Or.inr (Or.inr poly))
  · exact sub

/-- **Corollary 2.6**, CONDITIONAL on `EvertseInterface` and `BakerInterface`: the statement of
`CandidateI.NamedCompositions.homlift_printed`. -/
theorem homlift_of_inputs (ev : CandidateTrust.EvertseInterface)
    (baker : CandidateTrust.BakerInterface) (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i))
    (a : K) (ha : InDisc a)
    (hyp : CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
      (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ CandidateI.Lifts.SublistsSpecialize f a)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  have spec : CandidateI.Lifts.SublistsSpecialize f a := by
    rcases hyp with two | mark | poly | sub
    · exact sublists_of_inputs ev baker f hf ha (Or.inl two)
    · exact sublists_of_inputs ev baker f hf ha (Or.inr (Or.inl mark))
    · exact sublists_of_inputs ev baker f hf ha (Or.inr (Or.inr poly))
    · exact sub
  exact CandidateI.Lifts.homlift_of_sublists f hf a ha spec P d hom rel

end CandidateTrust.PrintedInputs

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let names := #[``CandidateTrust.PrintedInputs.paircones_of_evertse,
    ``CandidateTrust.PrintedInputs.strictLocal_of_evertse,
    ``CandidateTrust.PrintedInputs.shifts_of_evertse,
    ``CandidateTrust.PrintedInputs.paircones_full_of_evertse,
    ``CandidateTrust.PrintedInputs.firstpowers_iota_of_baker,
    ``CandidateTrust.PrintedInputs.pascalTwoThirds_of_baker,
    ``CandidateTrust.PrintedInputs.pascal_two_thirds_printed_of_baker,
    ``CandidateTrust.PrintedInputs.triples_transcendental_of_baker,
    ``CandidateI.PascalTriple.pascal_two_thirds_triples,
    ``CandidateI.PascalMultinomial.pascal_two_thirds_series,
    ``CandidateTrust.PrintedInputs.liftdegree_of_inputs,
    ``CandidateTrust.PrintedInputs.homlift_of_inputs,
    ``CandidateTrust.Thin92.thin_of_evertse,
    ``CandidateI.Thin.Final.thin_ac_proved, ``CandidateI.Thin.Final.thin_of_ev]
  let size ← checkUnion names
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"PRINTEDINPUTS closures free of the provider and of Matveev ({names.size} theorems, union {size}); standard axioms"
