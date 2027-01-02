import CandidateI.Directions
import CandidateI.Powers
import ArticleOne.I4BaseAnalytic

/-!
# Theorem A(1) at a place with the values exposed, and Corollary `scalar`

`CandidateI.A1.atPlace` and `CandidateI.A1.atPlaceVarying` state the rank and
ideal conclusion `FaceLocalBound φ f α` for the numbers `values51 φ α f i`,
which are defined as `tsum`s. This file restates them so that the statement
itself contains the convergence: each series converges absolutely at `φ α` in
the evaluation field, and its sum is the number used in the conclusion
(`Absolute`, from `hasValues51` and the place convergence of solutions). No
analytic hypothesis is added.

It then proves the value part of Corollary `scalar` in the new case
`dim_ℚ L(P) ≤ 2` of Article I, at every contracting place of every nonzero
algebraic `α` (`scalarAtPlace`) and in the given complex embedding
(`scalarComplex`): `F(α) ∈ K ⇔ F ∈ K(z) ⇔ P ∣ A_Θ` for all `Θ`, and
transcendence of `F(α)` when divisibility fails. The route is the one of the
stable `I4Base.Run102.scalarValueTwoPrimes`, with the new Theorem A(1) in
place of the two-prime theorem. No step uses the subspace theorem or Matveev's
bound (checked by `audit.sh`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Finset MvPolynomial
open scoped Classical

namespace CandidateI.Places
noncomputable section

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

/-- Absolute convergence at a contracting point of any complete normed field,
with the sum `values51`. -/
theorem absolute {F : Type} [NormedField F] [CompleteSpace F] (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (φ : K →+* F) (lt : ‖φ α‖ < 1) (i : I) :
    Absolute φ (φ α) (f i) (values51 φ α f i) :=
  ⟨hasValues51 hs sol φ lt i, I4Descenso.Specialization.converges φ (sol i) (φ α) lt⟩

/-- **Theorem A(1) of Article I at a contracting place, with the values.** The
hypotheses of `CandidateI.A1.atPlace`. The conclusion adds that every series
converges absolutely at `φ α`, with sum `values51 φ α f i`, the numbers of the
rank and ideal statement. -/
theorem atPlaceValues {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (Width.diffSpace P) ≤ 2)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧
      FaceLocalBound φ f α ∧ R1.functionalDegree f = ↑(classRank f) :=
  ⟨absolute hs (fun i => ⟨hs, hz i, P i, hP i, hr i⟩) φ lt,
    A1.atPlace hs P hP hz hr hd v φ nz lt⟩

/-- **Theorem A(1) of Article I as printed, at a contracting place, with the
values**: one alphabet `Sᵢ` per function (the hypotheses of
`CandidateI.A1.atPlaceVarying`); absolute convergence at `φ α` with sum
`values51 φ α f i`, rank and ideal of these values, functional degree. -/
theorem atPlaceVaryingValues {E : Type} [Field E] [NumberField E] (A : I → Alphabet)
    (hs : ∀ i, PrimeSet (A i)) (P : ∀ i, MvPolynomial (A i) K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp (A i) (P i) (f i)))
    (hd : Module.finrank ℚ (Width.diffSpace fun i =>
      widen (subset_biUnion_of_mem A (mem_univ i)) (P i)) ≤ 2)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧
      FaceLocalBound φ f α ∧ R1.functionalDegree f = ↑(classRank f) := by
  have hS : PrimeSet (univ.biUnion A) := fun p hp => by
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hp
    exact hs i p h
  have sol (i : I) : SolutionOn (univ.biUnion A) (f i) := by
    have sub : A i ⊆ univ.biUnion A := subset_biUnion_of_mem A (mem_univ i)
    refine ⟨hS, hz i, widen sub (P i), widenNe sub (hP i), ?_⟩
    rw [widenAction (hs i) hS sub _ (hz i)]
    exact hr i
  exact ⟨absolute hS sol φ lt, A1.atPlaceVarying A hs P hP hz hr hd v φ nz lt⟩

/-- The value at a place of a single series. -/
def placeValue {F : Type} [NormedField F] (φ : K →+* F) (α : K) (g : Series) : F :=
  values51 φ α (fun _ : Unit => g) ()

theorem diffSpace_unit (P : MvPolynomial S K) :
    Width.diffSpace (fun _ : Unit => P) = Width.diffSpan P := by
  simp [Width.diffSpace]

/-- **Corollary `scalar` of Article I, values, in the case `dim_ℚ L(P) ≤ 2`, at every
contracting place.** Let `P ≠ 0`, let `g(0) = 0` satisfy `P(V) g = R` with
`R = Σ_Θ A_Θ(V) Θ` (`expression S L A`), and suppose that the exponent
differences of `P` span at most two dimensions. Then at every place `v` of a
number field and every embedding `φ` of `K` into its evaluation field with
`0 < ‖φ α‖ < 1`: the series converges absolutely at `φ α` to `g(α)`;
`g(α) ∈ φ(K)` iff `g ∈ K(z)` iff `P ∣ A_Θ` for every `Θ`; and if divisibility
fails, `g(α)` is transcendental over `K`. -/
theorem scalarAtPlace {E : Type} [Field E] [NumberField E] {L : Labels} {g : Series}
    (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0) (A : L → MvPolynomial S K)
    (z : PowerSeries.constantCoeff g = 0) (eq : applyOp S P g = expression S L A)
    (hd : Module.finrank ℚ (Width.diffSpan P) ≤ 2)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    Absolute φ (φ α) g (placeValue φ α g) ∧
      ((∃ k : K, placeValue φ α g = φ k) ↔ g ∈ rational) ∧
      (g ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → @Transcendental K _ _ _ φ.toAlgebra (placeValue φ α g)) := by
  let _ := φ.toAlgebra
  have hr : AllowedRHS (applyOp S P g) := by rw [eq]; exact expressionAllowed hs A
  have hd' : Module.finrank ℚ (Width.diffSpace fun _ : Unit => P) ≤ 2 := by
    rw [diffSpace_unit]; exact hd
  obtain ⟨abs, loc, -⟩ := atPlaceValues (f := fun _ : Unit => g) hs (fun _ => P) (fun _ => hp)
    (fun _ => z) (fun _ => hr) hd' v φ nz lt
  have rat := scalarRational hs hp z eq
  -- transcendence when `g` is not rational
  have trans (h : g ∉ rational) : Transcendental K (placeValue φ α g) := by
    have li : LinearIndependent K (cl ∘ fun _ : Unit => g) :=
      linearIndependent_unique_iff.mpr fun e =>
        h ((Submodule.Quotient.mk_eq_zero rational).mp e)
    have hker := loc.1.2
    beta_reduce at hker
    rw [CandidateI.Powers.span_generators_eq_bot α li] at hker
    have alg : AlgebraicIndependent K (values51 φ α fun _ : Unit => g) :=
      algebraicIndependent_iff_ker_eq_bot.mpr hker
    exact alg.transcendental ()
  refine ⟨abs (), ⟨?_, ?_⟩, rat, fun nd => trans (mt rat.mp nd)⟩
  · rintro ⟨k, hk⟩
    by_contra nr
    have tr := trans nr
    rw [hk] at tr
    exact tr (isAlgebraic_algebraMap k)
  · intro hg
    obtain ⟨k, hk⟩ := I4Descenso.Specialization.regularAt φ hg (abs ()).1 (abs ()).2
    exact ⟨k, I4Descenso.Specialization.regularSum φ hk (abs ()).1 (abs ()).2⟩

/-- **Corollary `scalar` of Article I, values, in the case `dim_ℚ L(P) ≤ 2`, in the
given complex embedding** (every `α` with `0 < |α| < 1`), in the form of the
stable `I4Base.Run102.scalarValueTwoPrimes`, from the new Theorem A(1)
`CandidateI.A1.complex`. -/
theorem scalarComplex {L : Labels} {g : Series} (hs : PrimeSet S) {P : MvPolynomial S K}
    (hp : P ≠ 0) (A : L → MvPolynomial S K) (z : PowerSeries.constantCoeff g = 0)
    (eq : applyOp S P g = expression S L A) (hx : InDisc α)
    (hd : Module.finrank ℚ (Width.diffSpan P) ≤ 2) :
    ((∃ k : K, I4Base.germ g (embed α) = embed k) ↔ g ∈ rational) ∧
      (g ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → Transcendental K (I4Base.germ g (embed α))) := by
  have hr : AllowedRHS (applyOp S P g) := by rw [eq]; exact expressionAllowed hs A
  have sol : SolutionOn S g := ⟨hs, z, P, hp, hr⟩
  have hd' : Module.finrank ℚ (Width.diffSpace fun _ : Unit => P) ≤ 2 := by
    rw [diffSpace_unit]; exact hd
  have sp : Specializes (fun _ : Unit => g) α :=
    (A1.complex (f := fun _ : Unit => g) hs (fun _ => P) (fun _ => hp) (fun _ => z)
      (fun _ => hr) hd' hx).1
  have rat := scalarRational hs hp z eq
  have trans (h : g ∉ rational) : Transcendental K (I4Base.germ g (embed α)) := by
    obtain ⟨_, y, values, _, ideal⟩ := sp
    have li : LinearIndependent K (cl ∘ fun _ : Unit => g) :=
      linearIndependent_unique_iff.mpr fun e =>
        h ((Submodule.Quotient.mk_eq_zero rational).mp e)
    rw [generatorsTrivial values li] at ideal
    have read : I4Base.germ g (embed α) = y () := (values ()).tsum_eq
    rw [read]
    exact ((algebraicIndependent_iff_ker_eq_bot).mpr ideal).transcendental ()
  refine ⟨⟨?_, ?_⟩, rat, fun nd => trans (mt rat.mp nd)⟩
  · rintro ⟨k, hk⟩
    by_contra nr
    have tr := trans nr
    rw [hk] at tr
    exact tr (isAlgebraic_algebraMap k)
  · intro hf
    have sum := (converges sol (embed α) hx.2).of_norm.hasSum
    obtain ⟨k, r⟩ := regularAt hf sum
    exact ⟨k, regularSum r sum⟩

end
end CandidateI.Places
