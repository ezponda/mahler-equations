import ArticleOne.I4ExternalInputs
import ArticleOne.I4DispersaMeasure
import ArticleOne.I4DispersaPascalFamily
import ArticleOne.I4BaseSeedBoxJets
import ArticleOne.I4BaseSeedBoxFormalOrdinary
import ArticleOne.I4BaseJointSeedBox

noncomputable section
namespace I4Dispersa.R4
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Base.SeedBox
open scoped Classical

private theorem a3 (mat : I4ExternalInputs.MatveevRealQ) : A3 :=
  (theoremAOfMatveevQ (I4ExternalInputs.matveevQ_of_realQ mat)).2.2

section Measure
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {S : Alphabet}

/-- The coefficient house bound and strict nonvanishing in (sp:measure), over the
    specified number field and at the specified embedding. -/
theorem measure (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (B : I → MvPowerSeries S F) (D : MvPolynomial S F) (hd : D.coeff 0 = 1)
    (presentation : ∀ i, ∃ N : MvPolynomial S F, (D : MvPowerSeries S F) * B i = N)
    (ind : IndependentClasses B) (τ : F →+* ℂ) (α : F) (nz : α ≠ 0)
    (disc : ‖τ α‖ < 1) (β : I → F) :
    Printed.MeasureConclusion τ (Reduction.xi B τ α β) := by
  rcases isEmpty_or_nonempty I with empty | nonempty
  · exact Printed.emptyMeasureForHouse τ _
  · obtain ⟨w⟩ := Reduction.model D hd B presentation
    exact measure_at_house_fromMatveevQ w hs (I4ExternalInputs.matveevQ_of_realQ mat) ind nz disc β

/-- The version of (sp:measure) in which regularity is supplied one row
    at a time over the specified number field. -/
theorem measureOfRegularRows (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (B : I → MvPowerSeries S F)
    (reg : ∀ i, ∃ N D : MvPolynomial S F, D.coeff 0 = 1 ∧ (D : MvPowerSeries S F) * B i = N)
    (ind : IndependentClasses B) (τ : F →+* ℂ) (α : F) (nz : α ≠ 0)
    (disc : ‖τ α‖ < 1) (β : I → F) :
    Printed.MeasureConclusion τ (Reduction.xi B τ α β) := by
  choose N D hd eq using reg
  let Q : MvPolynomial S F := ∏ i, D i
  have one : Q.coeff 0 = 1 := by
    rw [← MvPolynomial.constantCoeff_eq]
    simp [Q, MvPolynomial.constantCoeff_eq, hd]
  refine measure mat hs B Q one (fun i => ?_) ind τ α nz disc β
  let R : MvPolynomial S F := ∏ j ∈ Finset.univ.erase i, D j
  have split : Q = R * D i := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  refine ⟨R * N i, ?_⟩
  rw [split, MvPolynomial.coe_mul, mul_assoc, eq, MvPolynomial.coe_mul]

end Measure

section Monomial
open MvPolynomial
variable {S : Alphabet} {I : Type} [Fintype I]

/-- The Taylor series in the printed definition of `F_B(α)`, indexed by exponents. -/
def pureValue (B : RowRing S) (α : K) : ℂ :=
  ∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a B) * embed α ^ index S a

def pureRank (B : I → RowRing S) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range ((polynomialRows S).mkQ ∘ B)))

/-- The printed affine equations, with the constant written as a single evaluation. -/
def pureRelations (B : I → RowRing S) (α : K) (β : I → K) : Set (MvPolynomial I K) :=
  {P | ∃ (c : I → K) (k : K), (∑ i, c i • B i) ∈ polynomialRows S ∧
    embed k = pureValue (∑ i, c i • B i) α ∧
    P = (∑ i, C (c i) * (X i - C (β i))) - C k}

private def pureLabels : Labels := {none}
private def impulseLabel : pureLabels := ⟨none, Finset.mem_singleton_self _⟩

private theorem eq_impulseLabel (j : pureLabels) : j = impulseLabel :=
  Subtype.ext (Finset.mem_singleton.mp j.property)

private theorem pureAction (hs : PrimeSet S) (b : RowRing S) :
    action (L := pureLabels) hs (fun _ => b) = operateRow hs b PowerSeries.X := by
  unfold action
  rw [Finset.sum_eq_single impulseLabel]
  · erw [impulseSeed_eq_X]
  · intro j _ hj
    exact (hj (eq_impulseLabel j)).elim
  · simp

omit [Fintype I] in
private theorem pureClassRank (B : I → RowRing S) :
    Operators.classRank (L := pureLabels) (fun i _ => B i) = pureRank B := by
  let E : (pureLabels → RowRing S ⧸ polynomialRows S) ≃ₗ[K] (RowRing S ⧸ polynomialRows S) :=
    { toFun := fun f => f impulseLabel
      invFun := fun b _ => b
      left_inv := fun f => funext fun j => congrArg f (eq_impulseLabel j).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold Operators.classRank pureRank
  rw [← LinearEquiv.finrank_map_eq E, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem pureValueOfSum (hs : PrimeSet S) (B : I → RowRing S) {α : K}
    {y : I → ℂ} (vals : Values (fun i => operateRow hs (B i) PowerSeries.X) α y)
    (c : I → K) : pureValue (∑ i, c i • B i) α = ∑ i, embed (c i) * y i := by
  let F := operatorSeries hs (PowerSeries.X : Series)
  have f : operateRow hs (∑ i, c i • B i) PowerSeries.X =
      ∑ i, c i • operateRow hs (B i) PowerSeries.X := by
    change F _ = ∑ i, c i • F (B i)
    simp only [map_sum,map_smul]
  let b : Unit → RowRing S := fun _ => ∑ i, c i • B i
  let v : Unit → ℂ := fun _ => ∑ i, embed (c i) * y i
  have values : Values (fun i => operateRow hs (b i) PowerSeries.X) α v := by
    intro i
    change HasSum (term (operateRow hs (∑ i, c i • B i) PowerSeries.X) (embed α)) _
    rw [f]
    exact linearSum vals c
  have e := congrFun (I4Base.impulseValue hs b α v values) ()
  simpa only [Reduction.xi, map_zero, zero_add, b, v, pureValue] using e

/-- The rank and all affine generators in Theorem (sp:t), with any offsets
    and without an independence hypothesis on the list of classes. -/
theorem monomialSeed (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i))
    {α : K} (ha : InDisc α) (β : I → K) :
    let ξ := Reduction.xi B embed α β
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range ξ)) = (pureRank B : Cardinal) ∧
    RingHom.ker (aeval ξ).toRingHom = Ideal.span (pureRelations B α β) := by
  let A (i : I) (_ : pureLabels) := B i
  have r (i : I) (_ : pureLabels) : RegularOperator S (B i) := reg i
  have eq (i : I) : action hs (A i) = operateRow hs (B i) PowerSeries.X :=
    pureAction hs (B i)
  have poly (i : I) : PolynomialSolution S (action hs (A i)) :=
    impulsePolynomial hs (A i) (r i) (fun j hj => (hj (Finset.mem_singleton.mp j.property)).elim)
  obtain ⟨_,y,vals,rank,ideal⟩ := (a3 mat S hs α ha I _ poly).1
  have val : Values (fun i => operateRow hs (B i) PowerSeries.X) α y := by
    intro i
    change HasSum (term (operateRow hs (B i) PowerSeries.X) (embed α)) (y i)
    rw [← eq i]
    exact vals i
  have zero := I4Base.impulseValue hs B α y val
  have yEq (i : I) : pureValue (B i) α = y i := by
    simpa only [Reduction.xi, map_zero,zero_add,pureValue] using congrFun zero i
  let T : MvPolynomial I K →ₐ[K] MvPolynomial I K := aeval fun i => C (β i) + X i
  let U : MvPolynomial I K →ₐ[K] MvPolynomial I K := aeval fun i => X i - C (β i)
  have ut : U.comp T = AlgHom.id K (MvPolynomial I K) := by
    ext i
    simp [T,U]
  have tu : T.comp U = AlgHom.id K (MvPolynomial I K) := by
    ext i
    simp [T,U]
  let E := AlgEquiv.ofAlgHom T U tu ut
  have ev : aeval (Reduction.xi B embed α β) = (aeval y).comp E.toAlgHom := by
    ext i
    simp [E,T,Reduction.xi, ← yEq,pureValue,embed]
  have gen : E.symm '' valueGenerators A y = pureRelations B α β := by
    have affineEq (c : I → K) (k : K) :
        E.symm (affine c k) = (∑ i, C (c i) * (X i - C (β i))) - C k := by
      change U (affine c k) = _
      simp [affine,U]
    have crit (c : I → K) : (∀ j, (∑ i, c i • A i j) ∈ polynomialRows S) ↔
        (∑ i, c i • B i) ∈ polynomialRows S :=
      ⟨fun h => h impulseLabel, fun h _ => h⟩
    ext P
    constructor
    · rintro ⟨_,⟨c,h,k,hk,rfl⟩,rfl⟩
      exact ⟨c,k,(crit c).mp h,hk.trans (pureValueOfSum hs B val c).symm,affineEq c k⟩
    · rintro ⟨c,k,h,hk,rfl⟩
      exact ⟨affine c k,⟨c,(crit c).mpr h,k,hk.trans (pureValueOfSum hs B val c),rfl⟩,
        affineEq c k⟩
  dsimp only
  constructor
  · rw [JetTransport.fieldsOfEquiv E ev.symm, rank, actionRank hs A r, pureClassRank B]
  · rw [JetTransport.idealOfEquiv E ev.symm, ideal, generatorEquality hs A r vals, ← gen, ← Ideal.map_span]
    exact (Ideal.map_comap_of_equiv E.symm.toRingEquiv).symm

end Monomial

section Jets
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- Corollary (jetcor) on the impulse components, at any nonzero algebraic point
    of the unit disc. Each row has its own Euler order. -/
theorem eulerJets (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    (pure : ∀ i j, j.val ≠ none → A i j = 0)
    (s : I → ℕ) {α : K} (ha : InDisc α) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (eulerGerm hs A s α))) =
      (Operators.classRank (transformedRows A s) : Cardinal) ∧
    RingHom.ker (MvPolynomial.aeval (eulerGerm hs A s α)).toRingHom =
      Ideal.span (valueGenerators (transformedRows A s) (eulerGerm hs A s α)) :=
  eulerRankIdeal hs A reg s ha (Or.inr ⟨a3 mat, pure⟩)

open JetTransport in
/-- Ordinary derivatives through order `m i - 1` for each input row of (jetcor). -/
theorem ordinaryJets (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    (pure : ∀ i j, j.val ≠ none → A i j = 0)
    (m : I → ℕ) {α : K} (ha : InDisc α) :
    let B := transformedRows (fun u : Initial m => A u.1) order
    let f := fun i => action hs (A i)
    let y := eulerValue (m := m) f α
    let z := ordinaryValue (m := m) f α
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range z)) =
      (Operators.classRank B : Cardinal) ∧
    ∃ e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K,
      RingHom.ker (MvPolynomial.aeval z).toRingHom =
        Ideal.span (e.symm '' valueGenerators B y) :=
  ordinaryRankGenerators hs A reg m ha (Or.inr ⟨a3 mat, pure⟩)

end Jets

section Pascal
variable {S : Alphabet}

/-- The functional part of (rectangle), including jets over any extension
    of the algebraic constants. -/
theorem pascalRectangleFunctional (hs : PrimeSet S) (hn : S.Nonempty)
    {f : Series} (hf : PascalOn (S := S) Finset.univ f) (N : S → ℕ) (l : ℕ)
    (L : Type) [Field L] [Algebra K L] :
    let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
    let z := fun i : Grid N × Fin (l+1) =>
      Functional.formalMap (K := K) (L := L) (ordinarySeries N f i)
    AlgebraicIndependent (Functional.Rat L) (z ∘ rimInclusion) ∧
    IntermediateField.adjoin (Functional.Rat L) (Set.range z) =
      IntermediateField.adjoin (Functional.Rat L) (Set.range (z ∘ rimInclusion)) ∧
    Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L) (Set.range z)) =
      ((((∏ p, N p) - ∏ p, (N p - 1)) * (l+1) : ℕ) : Cardinal) := by
  have eq : Equation (S := S) none f := by
    simpa only [Equation, impulseSeed_eq_X, PascalOn] using hf
  obtain ⟨_,_,h⟩ := ordinaryFunctional hs hn eq N (l+1)
  exact ⟨(h L).1,(h L).2.1,(h L).2.2.1⟩

/-- Corollary (rectangle) for the monomial seed, including all ordinary orders
    in `Fin (l+1)`, the boundary basis, and the transported local equations. -/
theorem pascalRectangle (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (hn : S.Nonempty) {f : Series} (hf : PascalOn (S := S) Finset.univ f)
    (N : S → ℕ) (l : ℕ) {α : K} (ha : InDisc α) :
    AlgebraicIndependent K (ordinary N f α ∘ rimInclusion (m := l+1)) ∧
    IntermediateField.adjoin K (Set.range (ordinary (m := l+1) N f α)) =
      IntermediateField.adjoin K (Set.range (ordinary N f α ∘ rimInclusion (m := l+1))) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (ordinary (m := l+1) N f α))) =
      ((((∏ p, N p) - ∏ p, (N p - 1)) * (l+1) : ℕ) : Cardinal) ∧
    ∃ (b : Grid N × Fin (l+1) → K)
      (E : MvPolynomial (Grid N × Fin (l+1)) K ≃ₐ[K] MvPolynomial (Grid N × Fin (l+1)) K),
      (∀ i, HasSum (term (rhs none N (l+1) i) (embed α)) (embed (b i))) ∧
      RingHom.ker (MvPolynomial.aeval (ordinary (m := l+1) N f α)).toRingHom =
        Ideal.comap E.toAlgHom.toRingHom (jetRows (fun j => jetWeight S j.val) b) := by
  have eq : Equation (S := S) none f := by
    simpa only [Equation, impulseSeed_eq_X, PascalOn] using hf
  exact ordinaryAt hs hn eq N (l+1) ha (Or.inr (Or.inr ⟨rfl,a3 mat⟩))

/-- The box of side ten on the three primes `2,3,5`, including derivative orders
    zero through `l`. -/
theorem pascalCube (mat : I4ExternalInputs.MatveevRealQ) (l : ℕ) {α : K} (ha : InDisc α) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      (ordinary (m := l+1) (fun _ : threePrimes.val => 10)
        (sparsePascalSeries threePrimes) α))) = ((271 * (l+1) : ℕ) : Cardinal) := by
  have rank := (pascalRectangle mat threePrimes.property.1 threePrimes.property.2
    (sparsePascalSeries_spec threePrimes) (fun _ => 10) l ha).2.2.1
  have count : threePrimes.val.card = 3 := by decide
  simpa [Finset.prod_const,count] using rank

/-- Corollary (jointpure) for any family satisfying the printed equations. -/
theorem jointPure (mat : I4ExternalInputs.MatveevRealQ) (f : PrimeAlphabet → Series)
    (hf : ∀ T, PascalOn (S := T.val) Finset.univ (f T)) {α : K} (ha : InDisc α) :
    AlgebraicIndependent K (fun i : PrimeAlphabet × ℕ =>
      iteratedDeriv i.2 (germ (f i.1)) (embed α)) :=
  sparsePascalFamily (fun _ hs => logInput_fromMatveevQ
    (I4ExternalInputs.matveevQ_of_realQ mat) hs) f hf α ha

theorem sparsePascalAtTwoThirds (mat : I4ExternalInputs.MatveevRealQ) :
    Transcendental K (germ (sparsePascalSeries threePrimes) (embed (2/3))) := by
  have h := jointPure mat sparsePascalSeries sparsePascalSeries_spec twoThirds
  simpa using h.transcendental (threePrimes,0)

end Pascal

end I4Dispersa.R4
