import trust.SparsePlaceInputs
import trust.PrintedInputs
import trust.OnePlaceInputs
import CandidateI.Principal

/-!
# The theorems of `CandidateI.Principal` that reach a development, on the inputs of Section 3

Eleven theorems of `CandidateI.Principal` reach the subspace provider or the Matveev library
(`theorem_A`, `theorem_2_1_b`, `theorem_2_1_c`, `theorem_6_3`, `theorem_8_1_cover`, `theorem_14_1`,
`series_after_14_1`, `corollary_14_4`, `theorem_14_1_measure`, `corollary_14_4_measure`,
`corollary_17_3`). The others, among them `abstract_statement`, `introduction_value`,
`functional_rank`, `symbols_of_list`, `theorem_9_2_introduction` and `corollary_15_4`, reach
neither; the report block lists the flags. For each of the eleven, `..._of_inputs`
below has the same statement (`type_of%`), CONDITIONAL on `CandidateTrust.EvertseInterface`
(input (a)), on `CandidateTrust.BakerInterface` (input (b)), or on both. Each proof is the proof in
`CandidateI.Principal` with the quoted theorem replaced by its version:

* `I6bA2.atPowerCondition`, `I4Base.markedAtPoint`, `StableI.Closed.commonPlace`: the cut versions
  `CandidateTrust.Evertse.*`;
* `StableI.Closed.thirdVarying`, `Port103.sparse`, `Port103.measure`: `CandidateTrust.Baker.*`;
* `CandidateI.PascalTriple.triples_transcendental`:
  `CandidateTrust.PrintedInputs.triples_transcendental_of_baker`;
* the convergence clauses of 14.1 and 14.4 (`CandidateI.PrincipalFamily.symbolSum`,
  `symbolSum_field`, `factor`) use no input and are quoted as they are;
* `ShiftsPrinted.paircones_full`, `PairconesPrinted.strictLocal_printed`:
  `CandidateTrust.PrintedInputs.*`;
* `SparsePlace.{thirdAtPlaceVarying, seedAtPlace, measureAtPlace}`:
  `CandidateTrust.SparsePlaceInputs.*`;
* `CandidateI.OnePlace.onePlace_printed`:
  `CandidateTrust.OnePlaceInputs.onePlace_printed_of_evertse`.

The private changes of notation of `CandidateI.Principal` are repeated here (they are private).
The `run_meta` block fails unless the union of the closures of the eleven versions contains no
constant of the subspace provider and none of the Matveev library, and each uses only the standard
axioms.
-/

set_option autoImplicit false

noncomputable section

namespace CandidateTrust.PrincipalInputs

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField CandidateI
open I4Base.Operators (action)
open CandidateI.Thin.Final (listSupport limitingSupport trace haff idealForms)
open scoped Classical IntermediateField ComplexConjugate

/-! ### The changes of notation of `CandidateI.Principal` -/

section Notation
variable {I : Type} [Fintype I] {S : Alphabet} {L : Labels}

theorem absoluteOf {f : Series} {α : K} {y : ℂ} (conv : Converges f)
    (lt : ‖embed α‖ < 1) (h : HasSum (term f (embed α)) y) : Absolute embed (embed α) f y :=
  ⟨h, conv _ lt⟩

theorem symbolForm {F : Type} [NormedField F] (hS : PrimeSet S) (φ : K →+* F)
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j)) {α : K} {y : I → F}
    (h : Specialization.RankAndIdeal φ (fun i => action hS (B i)) α y) :
    let _ := φ.toAlgebra
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] F).toRingHom = Ideal.span (idealForms B α) :=
  ⟨h.1.trans (congrArg Nat.cast (Operators.actionRank hS B reg)),
    h.2.trans (congrArg Ideal.span (Thin.Final.idealForms_eq hS B reg α).symm)⟩

theorem complexForm (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) {α : K} (lt : ‖embed α‖ < 1)
    (h : Specializes (fun i => action hS (B i)) α) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) := by
  obtain ⟨conv, y, vals, rank, ideal⟩ := h
  exact ⟨y, fun i => absoluteOf (conv i) lt (vals i),
    rank.trans (congrArg Nat.cast (Operators.actionRank hS B reg)),
    ideal.trans (congrArg Ideal.span (Thin.Final.idealForms_eq hS B reg α).symm)⟩

omit [Fintype I] in
theorem support_mem (B : I → L → RowRing S) (s : ℕ) :
    FacePrinted.PrintedSupport B s ↔ s ∈ listSupport B :=
  ⟨fun ⟨i, j, a, e, h⟩ => ⟨i, j, a, h, e⟩, fun ⟨i, j, a, h, e⟩ => ⟨i, j, a, e, h⟩⟩

omit [Fintype I] in
theorem support_set (B : I → L → RowRing S) :
    FacePrinted.PrintedSupport B = fun s => s ∈ listSupport B :=
  funext fun s => propext (support_mem B s)

omit [Fintype I] in
theorem limit_mem (B : I → L → RowRing S) (x : S → ℝ) :
    PairconesPrinted.PrintedLimit (FacePrinted.PrintedSupport B) x ↔ x ∈ limitingSupport B := by
  rw [Thin.Final.limitingSupport_eq, support_set]
  rfl

end Notation

/-! ### The versions -/

/-- **Theorem A**, CONDITIONAL on `EvertseInterface` (part (2)) and `BakerInterface` (part (3)):
the statement of `CandidateI.Principal.theorem_A`. -/
theorem theorem_A_of_inputs (ev : CandidateTrust.EvertseInterface)
    (baker : CandidateTrust.BakerInterface) : type_of% @CandidateI.Principal.theorem_A := by
  intro I _ S hS f R P hP hf hR equation
  have hr (i : I) : AllowedRHS (applyOp (S i) (P i) (f i)) := (equation i).symm ▸ hR i
  have poly (h : ∀ i, ∃ Q : Polynomial K, R i = Q) (i : I) : ∃ T, PolynomialSolution T (f i) :=
    ⟨S i, hS i, hf i, P i, hP i, (h i).imp fun _ e => (equation i).trans e⟩
  refine ⟨fun α nz lt h => ?_, fun h β nz E _ _ v φ lt => ?_⟩
  · have main : Conclusion f α := by
      rcases h with one | ⟨e, he, int, others⟩ | three
      · exact A1.complexVarying S hS P hP hf hr one ⟨nz, lt⟩
      · exact CandidateTrust.Evertse.I6bA2.atPowerCondition ev f ⟨nz, lt⟩ ⟨he, int, others⟩
          fun i => ⟨S i, hS i, hf i, P i, hP i, hr i⟩
      · exact CandidateTrust.Baker.StableI.Closed.thirdVarying baker ⟨nz, lt⟩ f (poly three)
    obtain ⟨⟨conv, y, vals, rank, ideal⟩, fun_rank⟩ := main
    exact ⟨y, fun i => absoluteOf (conv i) lt (vals i), rank.trans fun_rank.symm, fun_rank, ideal⟩
  · have main : (∀ i, Absolute φ (φ β) (f i) (values51 φ β f i)) ∧
        Specialization.RankAndIdeal φ f β (values51 φ β f) ∧
        R1.functionalDegree f = (classRank f : Cardinal) := by
      rcases h with one | three
      · obtain ⟨vals, bound, fun_rank⟩ :=
          Places.atPlaceVaryingValues S hS P hP hf hr one v φ nz lt
        exact ⟨vals, bound.1, fun_rank⟩
      · exact CandidateTrust.SparsePlaceInputs.thirdAtPlaceVarying_of_baker baker (poly three) v φ
          nz lt
    exact ⟨_, main.1, main.2.1.1.trans main.2.2.symm, main.2.2, main.2.1.2⟩

/-- **Theorem 2.1 (b)**, CONDITIONAL on `EvertseInterface`: the statement of
`CandidateI.Principal.theorem_2_1_b`. -/
theorem theorem_2_1_b_of_inputs (ev : CandidateTrust.EvertseInterface) :
    type_of% @CandidateI.Principal.theorem_2_1_b := by
  intro S L I _ hS B reg α nz lt e he integral conjugates
  exact complexForm hS B reg lt (CandidateTrust.Evertse.I4Base.markedAtPoint ev α e
    ⟨⟨nz, lt⟩, he, integral, conjugates⟩ S I _ (Operators.solutions hS B reg))

/-- **Theorem 2.1 (c)**, CONDITIONAL on `EvertseInterface`: the statement of
`CandidateI.Principal.theorem_2_1_c`. -/
theorem theorem_2_1_c_of_inputs (ev : CandidateTrust.EvertseInterface) :
    type_of% @CandidateI.Principal.theorem_2_1_c := by
  intro α nz lt r σ extends_r
  have restrict (v) : (σ v).comp (pointInclusion α) =
      (r.inclusion v).comp (completionEmbedding v) := RingHom.ext (extends_r v)
  obtain ⟨v, small, ind⟩ := CandidateTrust.Evertse.StableI.Closed.commonPlace ev r
    (pointInclusion α) (pointGenerator α) (fun z => nz (congrArg Subtype.val z))
    (InfinitePlace.mk (embed.comp (pointInclusion α))) lt σ restrict
  have small' : ‖σ v α‖ < 1 := (norm_evaluationPoint r (restrict v) _).trans_lt small
  exact ⟨v, small', fun S hS L I _ B reg => ⟨_, Thin.Final.values_exist hS B reg (σ v) small',
    symbolForm hS (σ v) B reg (Specialization.rankAndIdeal (σ v) _
      (fun i => ⟨S, Operators.solutions hS B reg i⟩) α small' ind)⟩⟩

/-- **Theorem 6.3**, CONDITIONAL on `EvertseInterface`: the statement of
`CandidateI.Principal.theorem_6_3`. -/
theorem theorem_6_3_of_inputs (ev : CandidateTrust.EvertseInterface) :
    type_of% @CandidateI.Principal.theorem_6_3 := by
  intro S L I _ hS B reg conductors ι _ b hb hb₁ strict cover
  obtain ⟨shifts, values⟩ := CandidateTrust.PrintedInputs.paircones_full_of_evertse ev
    (f := fun i => action hS (B i)) hS B reg
    (fun _ => rfl) (fun l h e => conductors h (e ▸ l.property)) hb hb₁ strict
    fun x h => cover x ((limit_mem B x).mp h)
  refine ⟨⟨Effective.density (3 ^ Fintype.card ι), by unfold Effective.density; positivity,
    fun d J => ?_⟩,
    fun α nz lt => complexForm hS B reg lt (values α ⟨nz, lt⟩)⟩
  rw [support_set] at shifts
  obtain ⟨M₀, h⟩ := Filter.eventually_atTop.mp (shifts d ⌈J⌉₊)
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨𝓔, range, card, apart⟩ := h M hM
  have larger : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ J * Real.exp M ∧ ∃ s : ℕ, s ∈ listSupport B ∧
      Real.exp M / (M : ℝ) ^ (Fintype.card S + 2) ≤ s ∧ s ∣ n} ⊆
      ShiftsPrinted.printedN S (fun s => s ∈ listSupport B) (Real.exp M) M ⌈J⌉₊ := by
    rintro n ⟨pos, le, s⟩
    exact ⟨pos, le.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil J) (Real.exp_pos _).le), s⟩
  have sums := ShiftsPrinted.sumsAtMost_mono larger d
  exact ⟨𝓔, range, card, fun x y ⟨j, hj, t, ht, ex⟩ ⟨k, hk, w, hw, ey⟩ =>
    apart x y ⟨j, hj, t, sums ht, ex⟩ ⟨k, hk, w, sums hw, ey⟩⟩

/-- **Theorem 8.1 under the support condition of Theorem 6.3**, CONDITIONAL on `EvertseInterface`:
the statement of `CandidateI.Principal.theorem_8_1_cover`. -/
theorem theorem_8_1_cover_of_inputs (ev : CandidateTrust.EvertseInterface) :
    type_of% @CandidateI.Principal.theorem_8_1_cover := by
  intro S L I _ hS B reg conductors ι _ b hb hb₁ strict cover α nz E _ _ v φ lt
  obtain ⟨vals, rank, bound⟩ := CandidateTrust.PrintedInputs.strictLocal_of_evertse ev
    (f := fun i => action hS (B i)) hS B reg (fun _ => rfl)
    (fun l h e => conductors h (e ▸ l.property)) hb hb₁ strict
    (fun x h => cover x ((limit_mem B x).mp h)) v φ nz lt
  obtain ⟨r, i⟩ := symbolForm hS φ B reg rank
  rw [← Thin.Final.idealForms_eq hS B reg α] at bound
  exact ⟨_, vals, r, i, bound⟩

/-- **Theorem 14.1**, rank and relations, CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.Principal.theorem_14_1`. -/
theorem theorem_14_1_of_inputs (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.Principal.theorem_14_1 := by
  intro S I _ hS B reg β α nz lt
  exact ⟨fun i => CandidateI.PrincipalFamily.symbolSum hS embed (reg i) lt,
    CandidateTrust.Baker.Port103.sparse baker hS B reg ⟨nz, lt⟩ β⟩

/-- **Corollary 14.4**, rank and relations, CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.Principal.corollary_14_4`. -/
theorem corollary_14_4_of_inputs (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.Principal.corollary_14_4 := by
  intro S I _ hS B reg β α nz E _ _ v φ lt
  exact ⟨fun i => CandidateI.PrincipalFamily.symbolSum hS φ (reg i) lt,
    CandidateTrust.SparsePlaceInputs.seedAtPlace_of_baker baker hS B reg v φ nz lt β⟩

/-- `I4Dispersa.R4.measureOfRegularRows` with `BakerInterface` in place of `MatveevRealQ` (same
proof, with `CandidateTrust.Baker.Port103.measure`, the cut version of `I4Dispersa.R4.measure`
at `Port103.realQ`). -/
theorem measureOfRegularRows_of_baker (baker : CandidateTrust.BakerInterface) {F I : Type}
    [Field F] [NumberField F] [Fintype I] {S : Alphabet} (hs : PrimeSet S)
    (B : I → MvPowerSeries S F)
    (reg : ∀ i, ∃ N D : MvPolynomial S F, D.coeff 0 = 1 ∧ (D : MvPowerSeries S F) * B i = N)
    (ind : I4Dispersa.IndependentClasses B) (τ : F →+* ℂ) (α : F) (nz : α ≠ 0)
    (disc : ‖τ α‖ < 1) (β : I → F) :
    I4Dispersa.Printed.MeasureConclusion τ (I4Base.Reduction.xi B τ α β) := by
  choose N D hd eq using reg
  let Q : MvPolynomial S F := ∏ i, D i
  have one : Q.coeff 0 = 1 := by
    rw [← MvPolynomial.constantCoeff_eq]
    simp [Q, MvPolynomial.constantCoeff_eq, hd]
  refine CandidateTrust.Baker.Port103.measure baker hs B Q one (fun i => ?_) ind τ α nz disc β
  let R : MvPolynomial S F := ∏ j ∈ Finset.univ.erase i, D j
  have split : Q = R * D i := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  refine ⟨R * N i, ?_⟩
  rw [split, MvPolynomial.coe_mul, mul_assoc, eq, MvPolynomial.coe_mul]

/-- **Theorem 14.1**, the bound (sp:measure), CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.Principal.theorem_14_1_measure`. -/
theorem theorem_14_1_measure_of_inputs (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.Principal.theorem_14_1_measure := by
  intro S I _ hS E _ _ τ B reg independent β α nz lt
  refine ⟨fun i => ?_, measureOfRegularRows_of_baker baker hS B reg independent τ α nz lt β⟩
  obtain ⟨j, rfl⟩ := CandidateI.PrincipalFamily.factor τ
  exact CandidateI.PrincipalFamily.symbolSum_field hS j embed (reg i) lt

/-- **Corollary 14.4**, the bound (sp:measure), CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.Principal.corollary_14_4_measure`. -/
theorem corollary_14_4_measure_of_inputs (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.Principal.corollary_14_4_measure := by
  intro S I _ hS E _ B reg independent β α nz E₁ _ _ v φ lt
  exact ⟨fun i => CandidateI.PrincipalFamily.symbolSum_field hS (algebraMap E K) φ (reg i) lt,
    CandidateTrust.SparsePlaceInputs.measureAtPlace_of_baker baker hS v φ E B reg independent
      nz lt β⟩

/-- **The series displayed after Theorem 14.1**, CONDITIONAL on `BakerInterface`: the statement of
`CandidateI.Principal.series_after_14_1`. -/
theorem series_after_14_1_of_inputs (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.Principal.series_after_14_1 :=
  ⟨CandidateI.PascalTriple.pascal_two_thirds_triples.summable,
    CandidateTrust.PrintedInputs.triples_transcendental_of_baker baker⟩

/-- **Corollary 17.3**, first assertion, with Theorem 2.1(c) at the place it gives, CONDITIONAL on
`EvertseInterface`: the statement of `CandidateI.Principal.corollary_17_3`. -/
theorem corollary_17_3_of_inputs (ev : CandidateTrust.EvertseInterface) :
    type_of% @CandidateI.Principal.corollary_17_3 := by
  intro α nz r σ extends_r v₀ lt
  exact CandidateTrust.OnePlaceInputs.onePlace_printed_of_evertse ev α nz r σ extends_r v₀ lt

end CandidateTrust.PrincipalInputs

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateTrust.PrincipalInputs.theorem_A_of_inputs,
      ``CandidateTrust.PrincipalInputs.theorem_2_1_b_of_inputs,
      ``CandidateTrust.PrincipalInputs.theorem_2_1_c_of_inputs,
      ``CandidateTrust.PrincipalInputs.theorem_6_3_of_inputs,
      ``CandidateTrust.PrincipalInputs.theorem_8_1_cover_of_inputs,
      ``CandidateTrust.PrincipalInputs.theorem_14_1_of_inputs,
      ``CandidateTrust.PrincipalInputs.corollary_14_4_of_inputs,
      ``CandidateTrust.PrincipalInputs.theorem_14_1_measure_of_inputs,
      ``CandidateTrust.PrincipalInputs.corollary_14_4_measure_of_inputs,
      ``CandidateTrust.PrincipalInputs.series_after_14_1_of_inputs,
      ``CandidateTrust.PrincipalInputs.corollary_17_3_of_inputs]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"PRINCIPALINPUTS closures free of the provider and of Matveev (union {size}); standard axioms"

/-! Report (as in `trust.LD3Check`): for each theorem of `CandidateI.Principal` above and each version, whether its
closure reaches the subspace provider and the Matveev library. Fails unless only the standard axioms are used. -/
open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let names := #[``CandidateI.Principal.theorem_A,
    ``CandidateI.Principal.theorem_2_1_b,
    ``CandidateI.Principal.theorem_2_1_c,
    ``CandidateI.Principal.theorem_6_3,
    ``CandidateI.Principal.theorem_8_1_cover,
    ``CandidateI.Principal.theorem_14_1,
    ``CandidateI.Principal.corollary_14_4,
    ``CandidateI.Principal.theorem_14_1_measure,
    ``CandidateI.Principal.corollary_14_4_measure,
    ``CandidateI.Principal.series_after_14_1,
    ``CandidateI.Principal.corollary_17_3,
    ``CandidateI.Principal.abstract_statement,
    ``CandidateI.Principal.introduction_value,
    ``CandidateI.Principal.functional_rank,
    ``CandidateI.Principal.symbols_of_list,
    ``CandidateI.Principal.theorem_9_2_introduction,
    ``CandidateI.Principal.corollary_15_4,
    ``CandidateTrust.PrincipalInputs.theorem_A_of_inputs,
    ``CandidateTrust.PrincipalInputs.theorem_2_1_b_of_inputs,
    ``CandidateTrust.PrincipalInputs.theorem_2_1_c_of_inputs,
    ``CandidateTrust.PrincipalInputs.theorem_6_3_of_inputs,
    ``CandidateTrust.PrincipalInputs.theorem_8_1_cover_of_inputs,
    ``CandidateTrust.PrincipalInputs.theorem_14_1_of_inputs,
    ``CandidateTrust.PrincipalInputs.corollary_14_4_of_inputs,
    ``CandidateTrust.PrincipalInputs.theorem_14_1_measure_of_inputs,
    ``CandidateTrust.PrincipalInputs.corollary_14_4_measure_of_inputs,
    ``CandidateTrust.PrincipalInputs.series_after_14_1_of_inputs,
    ``CandidateTrust.PrincipalInputs.corollary_17_3_of_inputs]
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
