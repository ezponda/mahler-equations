import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.SparsePlaceMeasure
import CandidateI.Places
import ArticleOne.Transport104

/-!
# Theorem A(3) of Article I at every contracting place

Article I, `papers/I/sparse.tex`, Corollary `sp:finite`, and Theorem `toc:rank`, case (3): right-hand
sides that are polynomials, any finite sets of prime bases.

* `thirdAtNorm`: absolute convergence, rank and ideal for an embedding `φ : ℚ̄ → F` into any
  complete normed field with `LocalNorm φ`, from the relation-free statement `noRelation` over
  number fields;
* `thirdAtFinitePlace`: the same at every finite place, for the usual absolute value of the
  completion (`finitePowerRankAndIdeal`);
* `thirdAtPlace`: at every place, with one alphabet per function (`thirdAtPlaceVarying`).

External input: (b) of the paper, through `Port103.realQ : I4Base.AllPrimeLogs`, as in
the stable `Port103.third`. The theorems `...OfRealQ` take that statement as an argument; the
closed theorems apply them to `Port103.realQ`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.SparsePlace
open ArticleI ArticleI.Manuscript I4Dispersa I4Base.Reduction I4Base.Descent I4Contacto Finset
  NumberField
open I4Descenso.Specialization (RankAndIdeal rankAndIdealSub Converges
  operatorConverges)
open scoped Classical

/-! ### From number fields to `ℚ̄` -/

section Descent
variable {F J : Type} [NormedField F] [CompleteSpace F] [Fintype J] {S : Alphabet} {φ : K →+* F}

/-- No relation over `ℚ̄` between the values of symbols with independent classes. -/
theorem algValues [Nonempty J] (hs : PrimeSet S) (logs : LogInput S) (ln : Thin.Final.LocalNorm φ)
    (D : MvPolynomial S K) (hd : D.coeff 0 = 1) (N : J → MvPolynomial S K)
    (B : J → MvPowerSeries S K) (eq : ∀ i, (D : MvPowerSeries S K) * B i = N i)
    (ind : IndependentClasses B) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) (β : J → K)
    (P : MvPolynomial J K) (ne : P ≠ 0) : MvPolynomial.eval₂Hom φ (xi B φ α β) P ≠ 0 := by
  obtain ⟨L, _, t⟩ := finiteField (data D N α β ∪ coeffs P)
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨Q, e⟩ := descend L P (fun x h => t x (mem_union_right _ h))
  have q : Q ≠ 0 := by
    rintro rfl
    exact ne (by rw [← e, map_zero])
  obtain ⟨A, M, a, b, one, da, mp, aa, bb⟩ := liftData D N α β hd L
    (fun x h => t x (mem_union_left _ h))
  obtain ⟨C, l⟩ := I4Base.Norm.integralSeries (inc L) A one M B
    (fun i => by rw [da, mp]; exact eq i)
  have ci : IndependentClasses C := classes L B C (fun i => (l i).2) ind
  obtain ⟨w⟩ := model A one C (fun i => ⟨M i, (l i).1⟩)
  have ve : xi C (φ.comp (inc L)) a b = xi B φ α β := by
    funext i
    simp only [xi, ← (l _).2, MvPowerSeries.coeff_map, RingHom.comp_apply, aa, bb]
  have an : a ≠ 0 := by
    rintro rfl
    exact nz (by rw [← aa, map_zero])
  have ad : ‖(φ.comp (inc L)) a‖ < 1 := by rwa [RingHom.comp_apply, aa]
  rw [← e, ← ve]
  change MvPolynomial.eval₂ φ _ (MvPolynomial.map (inc L) Q) ≠ 0
  rw [MvPolynomial.eval₂_map]
  exact noRelation w hs logs ci (localAt_of_localNorm ln L) an ad b Q q

omit [CompleteSpace F] [Fintype J] in
/-- The value of the solution with symbol `B` is `F_B(α)`. -/
theorem impulseValue (hs : PrimeSet S) (B : J → RowRing S) (α : K) :
    xi B φ α (fun _ => 0) = fun j =>
      I4Descenso.Specialization.value φ (operateRow hs (B j) PowerSeries.X) (φ α) := by
  funext j
  rw [full hs, map_zero, zero_add]
  unfold value term I4Descenso.Specialization.value I4Descenso.Specialization.term
  simp_rw [I4Base.impulseCut hs B]

/-- Algebraic independence, at `φ`, of the values of polynomial solutions with independent
classes. -/
theorem independentAt (logs : I4Base.AllPrimeLogs) (hs : PrimeSet S) (ln : Thin.Final.LocalNorm φ)
    {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) (h : J → Series)
    (sol : ∀ j, I4Base.PolynomialSolution S (h j)) (li : LinearIndependent K (cl ∘ h)) :
    I4Descenso.Specialization.IndependentAt φ (fun j => I4Descenso.Specialization.value φ (h j) (φ α)) := by
  rcases isEmpty_or_nonempty J with empty | nonempty
  · unfold I4Descenso.Specialization.IndependentAt
    let _ := φ.toAlgebra
    exact algebraicIndependent_empty_type
  obtain ⟨U, _, hU, b⟩ := I4Base.enlarge hs sol
  let B (j : J) : RowRing U := profile U 1 (h j)
  have ind : I4Base.IndependentSymbols B := I4Base.symbols (f := h) hU (fun j => (b j).2) li
  obtain ⟨D, N, one, d⟩ := commonBandDenominator U B (fun j => (b j).1)
  have eq (i : J) : (D : RowRing U) * B i = (N i : RowRing U) := by
    simpa [apply_ite, ite_smul] using d (fun j => if i = j then 1 else 0)
  have y : (fun j => I4Descenso.Specialization.value φ (h j) (φ α)) = xi B φ α (fun _ => 0) := by
    rw [impulseValue hU]
    funext j
    exact congrArg (fun f => I4Descenso.Specialization.value φ f (φ α)) (b j).2
  rw [y]
  unfold I4Descenso.Specialization.IndependentAt
  let _ := φ.toAlgebra
  refine algebraicIndependent_iff_injective_aeval.mpr ((injective_iff_map_eq_zero _).mpr ?_)
  intro P z
  by_contra ne
  exact algValues hU (logs U hU) ln D ((MvPolynomial.constantCoeff_eq D).symm.trans one) N B eq
    ind nz lt (fun _ => 0) P ne z

end Descent

/-! ### Theorem A(3) -/

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

/-- The estimate for linear forms in logarithms used in the proof, from input (b). -/
theorem primeLogs (mat : I4Base.AllPrimeLogs) : I4Base.AllPrimeLogs :=
  fun _ hs => mat _ hs

/-- Rank and ideal for polynomial right-hand sides, for an embedding with `LocalNorm`, from (b). -/
theorem thirdAtNormOfRealQ (mat : I4Base.AllPrimeLogs) {F : Type} [NormedField F]
    [CompleteSpace F] {φ : K →+* F} (ln : Thin.Final.LocalNorm φ) (hs : PrimeSet S)
    (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    RankAndIdeal φ f α (values51 φ α f) :=
  rankAndIdealSub φ f (fun i => ⟨S, I4Base.solution (sol i)⟩) α lt
    fun _ _ a _ li => independentAt (primeLogs mat) hs ln nz lt (f ∘ a) (fun j => sol (a j)) li

/-- Rank and ideal at a finite contracting place, from (b). -/
theorem finiteOfRealQ (mat : I4Base.AllPrimeLogs) {E : Type} [Field E] [NumberField E]
    (hs : PrimeSet S) (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (v : FinitePlace E)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    RankAndIdeal φ f α (values51 φ α f) :=
  finitePowerRankAndIdeal v φ α f (thirdAtNormOfRealQ mat (Thin.Final.localNorm_finite v φ) hs sol
    nz (finitePowerContracting v φ lt))

/-- Rank and ideal at every contracting place, from (b). -/
theorem placeOfRealQ (mat : I4Base.AllPrimeLogs) {E : Type} [Field E] [NumberField E]
    (hs : PrimeSet S) (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    RankAndIdeal φ f α (values51 φ α f) := by
  rcases v with v | v
  · change K →+* ℂ at φ
    exact thirdAtNormOfRealQ mat (Thin.Final.localNorm_complex φ) hs sol nz lt
  · exact finiteOfRealQ mat hs sol v φ nz lt

/-- **Theorem A(3) at a finite contracting place** (Corollary `sp:finite`, rank and ideal). Let
the `f i` have polynomial right-hand sides over the prime bases `S`, let `v` be a finite place of a
number field and `φ` an embedding of `ℚ̄` into the completed algebraic closure at `v`, and let
`0 < |α|_v < 1`. Then the series converge absolutely at `φ α`; the values have transcendence
degree equal to the rank of the classes; their ideal of relations is generated by the affine
relations; and the functional degree is the same rank. -/
theorem thirdAtFinitePlace [ExternalInput.Logarithms] {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (v : FinitePlace E)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ RankAndIdeal φ f α (values51 φ α f) ∧
      R1.functionalDegree f = ↑(classRank f) :=
  ⟨Places.absolute hs (fun i => I4Base.solution (sol i)) φ lt,
    finiteOfRealQ Port103.realQ hs sol v φ nz lt,
    I4Base.PrintedFace.functionalDegree hs fun i => I4Base.solution (sol i)⟩

/-- **Theorem A(3) at every contracting place**, one alphabet for the list. -/
theorem thirdAtPlace [ExternalInput.Logarithms] {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (sol : ∀ i, I4Base.PolynomialSolution S (f i)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ RankAndIdeal φ f α (values51 φ α f) ∧
      R1.functionalDegree f = ↑(classRank f) :=
  ⟨Places.absolute hs (fun i => I4Base.solution (sol i)) φ lt,
    placeOfRealQ Port103.realQ hs sol v φ nz lt,
    I4Base.PrintedFace.functionalDegree hs fun i => I4Base.solution (sol i)⟩

/-- Polynomial solutions over several alphabets are polynomial solutions over their union. -/
theorem commonPolynomial (sol : ∀ i, ∃ T, I4Base.PolynomialSolution T (f i)) :
    ∃ T, PrimeSet T ∧ ∀ i, I4Base.PolynomialSolution T (f i) := by
  choose T s using sol
  have ht := I4Base.unionPrime T (fun i => (s i).1)
  refine ⟨_, ht, fun i => ?_⟩
  obtain ⟨hi, z, P, hp, R, e⟩ := s i
  have sub := subset_biUnion_of_mem T (mem_univ i)
  exact ⟨ht, z, _, widenNe sub hp, R, (widenAction hi ht sub P z).trans e⟩

/-- **Theorem A(3) as printed, at every contracting place**: each `f i` solves an equation with
polynomial right-hand side over its own set of prime bases. -/
theorem thirdAtPlaceVarying [ExternalInput.Logarithms] {E : Type} [Field E] [NumberField E]
    (sol : ∀ i, ∃ T, I4Base.PolynomialSolution T (f i)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ RankAndIdeal φ f α (values51 φ α f) ∧
      R1.functionalDegree f = ↑(classRank f) := by
  obtain ⟨T, ht, s⟩ := commonPolynomial sol
  exact thirdAtPlace ht s v φ nz lt

end CandidateI.SparsePlace
