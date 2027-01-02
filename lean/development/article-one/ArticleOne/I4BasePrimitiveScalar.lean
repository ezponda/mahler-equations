import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BasePrimitiveSeeds
import ArticleOne.I4BaseMain

noncomputable section
namespace I4Base.PrimitiveSeeds
open ArticleI ArticleI.Manuscript MvPolynomial
open scoped Classical Polynomial

variable {S : Alphabet} {L : Labels} {f : Series} {α : K}

/-- The existence test, with the normalization, uniqueness and convergence
of a solution. The numerators may already have been expanded in a larger alphabet. -/
theorem scalarCriterionOn (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    (A : L → MvPolynomial S K) :
    (∃! f : Series, PowerSeries.constantCoeff f = 0 ∧
      applyOp S P f = expression S L A ∧ Converges f) ↔
      ∀ j, ∃ D : MvPolynomial S K, constantCoeff D = 1 ∧ P ∣ D * A j := by
  constructor
  · rintro ⟨f,⟨zero,eq,_⟩,_⟩ j
    obtain ⟨B,h,_⟩ := (scalarForm hs hp A f).mp ⟨zero,eq⟩
    exact (regularQuotient_iff P (A j)).mp ⟨B j,h j⟩
  · intro h
    choose B reg using fun j => (regularQuotient_iff P (A j)).mpr (h j)
    let f := Operators.action hs B
    obtain ⟨zero,eq⟩ := (scalarForm hs hp A f).mpr ⟨B,reg,rfl⟩
    refine ⟨f,⟨zero,eq,converges ⟨hs,zero,P,hp,eq.symm ▸ expressionAllowed hs A⟩⟩,?_⟩
    rintro g ⟨z,e,_⟩
    exact uniqueness hs hp (z.trans zero.symm) (e.trans eq.symm)

private theorem singletonClasses (h : f ∉ rational) :
    LinearIndependent K (cl ∘ (fun _ : Unit => f)) :=
  linearIndependent_unique_iff.mpr fun eq => h ((Submodule.Quotient.mk_eq_zero rational).mp eq)

private theorem transcendentalValue (sp : Specializes (fun _ : Unit => f) α)
    (h : f ∉ rational) : Transcendental K (germ f (embed α)) := by
  obtain ⟨_,y,values,_,ideal⟩ := sp
  rw [generatorsTrivial values (singletonClasses h)] at ideal
  have read : germ f (embed α) = y () := (values ()).tsum_eq
  rw [read]
  exact ((algebraicIndependent_iff_ker_eq_bot).mpr ideal).transcendental ()

private theorem markedSingleton [ExternalInput.Evertse] (sol : SolutionOn S f) {e : ℕ} (h : printedMark α e) :
    Specializes (fun _ : Unit => f) α := by
  let j := I4Descenso.pointInclusion α
  let x := I4Descenso.pointGenerator α
  have mark := (markedPoint_iff α e).mpr h
  exact PrintedMark.specializes j x e mark (fun _ => ⟨S,sol⟩)

/-- The algebraic-value test of scalar, in the fixed complex inclusion.
The polynomial branch receives the Part III theorem explicitly. -/
theorem scalarValue [ExternalInput.Evertse] (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    (A : L → MvPolynomial S K) (z : PowerSeries.constantCoeff f = 0)
    (eq : applyOp S P f = expression S L A) (hx : InDisc α)
    (cover : (∃ e, printedMark α e) ∨ (∃ R : K[X], applyOp S P f = (R : Series) ∧ A3)) :
    ((∃ k : K, germ f (embed α) = embed k) ↔ f ∈ rational) ∧
      (f ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → Transcendental K (germ f (embed α))) := by
  have sol : SolutionOn S f := ⟨hs,z,P,hp,eq.symm ▸ expressionAllowed hs A⟩
  have sp : Specializes (fun _ : Unit => f) α := by
    rcases cover with ⟨e,mark⟩ | ⟨R,r,a3⟩
    · exact markedSingleton sol mark
    · exact (a3 S hs α hx Unit _ (fun _ => ⟨hs,z,P,hp,R,r⟩)).1
  have rat := scalarRational hs hp z eq
  refine ⟨⟨?_,?_⟩,rat,fun nd => transcendentalValue sp (mt rat.mp nd)⟩
  · rintro ⟨k,hk⟩
    by_contra nr
    have tr := transcendentalValue sp nr
    rw [hk] at tr
    exact tr (isAlgebraic_algebraMap k)
  · intro hf
    have sum := (converges sol (embed α) hx.2).of_norm.hasSum
    obtain ⟨k,r⟩ := regularAt hf sum
    exact ⟨k,regularSum r sum⟩

theorem scalarFunctionalTranscendental (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    (A : L → MvPolynomial S K) (z : PowerSeries.constantCoeff f = 0)
    (eq : applyOp S P f = expression S L A) (nd : ¬ ∀ j, P ∣ A j) :
    letI : Algebra R1.RationalField R1.LaurentField := rayLaurentRationalField.toAlgebra
    Transcendental R1.RationalField (HahnSeries.ofPowerSeries ℤ K f) := by
  let _ : Algebra R1.RationalField R1.LaurentField := rayLaurentRationalField.toAlgebra
  have sol : SolutionOn S f := ⟨hs,z,P,hp,eq.symm ▸ expressionAllowed hs A⟩
  have ind := PrintedFace.functionEval_injective hs (f := fun _ : Unit => f) (fun _ => sol)
    (singletonClasses (mt (scalarRational hs hp z eq).mp nd))
  exact (R1.independentOverRationalField ind).transcendental ()

/-- The example after seed. The zero constant coefficient of X_p+X_q
allows the quotient of that same numerator, but rules out X_p as a numerator. -/
theorem zeroOriginExample (p q : S) (ne : p ≠ q) :
    (∃ B : RowRing S, RegularOperator S B ∧
      ((X p + X q : MvPolynomial S K) : RowRing S) * B = (X p + X q : MvPolynomial S K)) ∧
    ¬ (∃ B : RowRing S, RegularOperator S B ∧
      ((X p + X q : MvPolynomial S K) : RowRing S) * B = (X p : MvPolynomial S K)) := by
  refine ⟨⟨1,⟨1,1,by simp,by simp⟩,by simp⟩,?_⟩
  rintro ⟨B,_,eq⟩
  rw [MvPolynomial.coe_add,MvPolynomial.coe_X,MvPolynomial.coe_X] at eq
  have atP := congrArg (MvPowerSeries.coeff (Finsupp.single p 1)) eq
  have atQ := congrArg (MvPowerSeries.coeff (Finsupp.single q 1)) eq
  have pq : Finsupp.single p (1 : ℕ) ≠ Finsupp.single q 1 := by
    intro e
    have read := DFunLike.congr_fun e p
    rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne ne] at read
    omega
  simp [add_mul,Valuation.coeff_X_mul,MvPowerSeries.coeff_X,
    Finsupp.single_eq_of_ne ne,Finsupp.single_eq_of_ne ne.symm,pq.symm] at atP atQ
  exact zero_ne_one (atQ.symm.trans atP)

end I4Base.PrimitiveSeeds
