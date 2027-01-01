import ArticleOne.I4BaseArticleR4

noncomputable section
namespace I4Base.Operators
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

def action (hs : PrimeSet S) (B : L → RowRing S) : Series :=
  ∑ j : L, operateRow hs (B j) (basisSeed j.val)

theorem actionCombination (hs : PrimeSet S) (A : I → L → RowRing S) (c : I → K) :
    action hs (fun j => ∑ i, c i • A i j) = ∑ i, c i • action hs (A i) := by
  simp only [action,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change operatorSeries hs (basisSeed j.val) (∑ i, c i • A i j) =
    ∑ i, c i • operatorSeries hs (basisSeed j.val) (A i j)
  simp only [map_sum,map_smul]

theorem polynomialAction (hs : PrimeSet S) (P : L → MvPolynomial S K) :
    action hs (fun j => (P j : RowRing S)) = expression S L P := by
  simp only [action,expression,operateRow_polynomial hs _ (basisZero _)]

theorem action_zero (hs : PrimeSet S) (B : L → RowRing S) :
    PowerSeries.constantCoeff (action hs B) = 0 := by
  simp [action,operateRow_zeroCoeff]

theorem action_clear (hs : PrimeSet S) (B : L → RowRing S)
    (D : MvPolynomial S K) (N : L → MvPolynomial S K)
    (eq : ∀ j, (D : RowRing S) * B j = N j) :
    applyOp S D (action hs B) = expression S L N := by
  obtain ⟨m,hm⟩ := opLinear hs D
  rw [← hm,action,expression,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hm,operateRow_polynomial_mul,eq,operateRow_polynomial hs _ (basisZero _)]

theorem commonVector (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j)) :
    ∃ (D : MvPolynomial S K) (N : I → L → MvPolynomial S K), constantCoeff D = 1 ∧
      ∀ i j, (D : RowRing S) * A i j = N i j := by
  obtain ⟨D,N,one,h⟩ := commonBandDenominator S
    (fun p : I × L => A p.1 p.2) (fun p => reg p.1 p.2)
  refine ⟨D,fun i j => N (i,j),one,fun i j => ?_⟩
  simpa [apply_ite,ite_smul] using h (fun p => if (i,j) = p then 1 else 0)

def rowInclusion (S : Alphabet) : MvPolynomial S K →ₗ[K] RowRing S where
  toFun P := P
  map_add' := MvPolynomial.coe_add
  map_smul' c P := MvPolynomial.coe_smul P c

def polynomialRows (S : Alphabet) : Submodule K (RowRing S) :=
  (rowInclusion S).range

theorem mem_polynomialRows {B : RowRing S} :
    B ∈ polynomialRows S ↔ ∃ P : MvPolynomial S K, (P : RowRing S) = B := Iff.rfl

theorem polynomialRealization (hs : PrimeSet S) (A : I → L → RowRing S) (c : I → K) :
    (∀ j, (∑ i, c i • A i j) ∈ polynomialRows S) ↔
      ∃ P : L → MvPolynomial S K,
        (∀ j, (P j : RowRing S) = ∑ i, c i • A i j) ∧
        ∑ i, c i • action hs (A i) = expression S L P := by
  constructor
  · intro h
    choose P eq using fun j => mem_polynomialRows.mp (h j)
    exact ⟨P,eq,by rw [← actionCombination,← polynomialAction,funext eq]⟩
  · rintro ⟨P,eq,_⟩ j
    exact mem_polynomialRows.mpr ⟨P j,eq j⟩

def symbolClass (B : L → RowRing S) : L → RowRing S ⧸ polynomialRows S :=
  fun j => (polynomialRows S).mkQ (B j)

theorem actionCriterion (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (c : I → K) :
    (∑ i, c i • action hs (A i)) ∈ rational ↔
      ∀ j, (∑ i, c i • A i j) ∈ polynomialRows S := by
  obtain ⟨D,N,one,h⟩ := commonVector A reg
  have dn : D ≠ 0 := by intro e; simp [e] at one
  have eq (i : I) := action_clear hs (A i) D (N i) (h i)
  rw [(ArticleI.functionalRank hs dn (fun i => action_zero hs (A i)) eq).1 c]
  apply forall_congr'
  intro j
  have clear : (D : RowRing S) * (∑ i, c i • A i j) = ((∑ i, c i • N i j : MvPolynomial S K) : RowRing S) := by
    simp only [Finset.mul_sum,mul_smul_comm,h]
    change (∑ i, c i • rowInclusion S (N i j)) = rowInclusion S (∑ i, c i • N i j)
    simp only [map_sum,map_smul]
  rw [mem_polynomialRows]
  have unit : IsUnit (D : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,one]
    exact isUnit_one
  constructor
  · rintro ⟨P,p⟩
    refine ⟨P,unit.mul_left_cancel ?_⟩
    rw [clear,← MvPolynomial.coe_mul,p]
  · rintro ⟨P,p⟩
    refine ⟨P,MvPolynomial.coe_injective S K ?_⟩
    rw [MvPolynomial.coe_mul,p,clear]

theorem solutions (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) :
    ∀ i, SolutionOn S (action hs (A i)) := by
  obtain ⟨D,N,one,h⟩ := commonVector A reg
  have dn : D ≠ 0 := by intro e; simp [e] at one
  intro i
  refine ⟨hs,action_zero hs (A i),D,dn,?_⟩
  rw [action_clear hs (A i) D (N i) (h i)]
  exact expressionAllowed hs (N i)

def classRank (A : I → L → RowRing S) :=
  Module.finrank K (Submodule.span K (Set.range (symbolClass ∘ A)))

theorem actionRank (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) :
    ArticleI.classRank (fun i => action hs (A i)) = classRank A := by
  let G := Fintype.linearCombination K (cl ∘ fun i => action hs (A i))
  let H := Fintype.linearCombination K (symbolClass ∘ A)
  have ker : G.ker = H.ker := by
    ext c
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    have hg : G c = cl (∑ i, c i • action hs (A i)) := by
      simp only [G,Fintype.linearCombination_apply,Function.comp_apply,map_sum,map_smul]
    have hh (j : L) : H c j = (polynomialRows S).mkQ (∑ i, c i • A i j) := by
      simp [H,Fintype.linearCombination_apply,symbolClass,Finset.sum_apply]
    rw [hg,cl,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,actionCriterion hs A reg,funext_iff]
    simp only [hh,Pi.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rw [ArticleI.classRank,classRank,← Fintype.range_linearCombination,← Fintype.range_linearCombination]
  have h := G.finrank_range_add_finrank_ker
  rw [ker,← H.finrank_range_add_finrank_ker] at h
  exact Nat.add_right_cancel h

/-- At the point the constant in an affine relation is the value of the
rational combination corresponding to the polynomial vector. -/
def valueGenerators (A : I → L → RowRing S) (y : I → ℂ) : Set (MvPolynomial I K) :=
  {P | ∃ c : I → K, (∀ j, (∑ i, c i • A i j) ∈ polynomialRows S) ∧
    ∃ k : K, embed k = ∑ i, embed (c i) * y i ∧ P = affine c k}

private theorem generatorMembership {f : I → Series} {α : K} {y : I → ℂ}
    (vals : Values f α y) {P : MvPolynomial I K} :
    P ∈ generators f α ↔ ∃ c : I → K, (∑ i, c i • f i) ∈ rational ∧
      ∃ k : K, embed k = ∑ i, embed (c i) * y i ∧ P = affine c k := by
  constructor
  · rintro ⟨c,k,v,rfl⟩
    have rationality : (∑ i, c i • f i) ∈ rational := by
      obtain ⟨n,d,eq,_,_⟩ := v
      exact ⟨n,d,eq⟩
    exact ⟨c,rationality,k,(regularSum v (linearSum vals c)).symm,rfl⟩
  · rintro ⟨c,h,k,v,hp⟩
    obtain ⟨a,ha⟩ := regularAt h (linearSum vals c)
    have eq : a = k := embed.injective ((regularSum ha (linearSum vals c)).symm.trans v.symm)
    exact ⟨c,k,eq ▸ ha,hp⟩

theorem generatorEquality (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) {α : K} {y : I → ℂ}
    (vals : Values (fun i => action hs (A i)) α y) :
    generators (fun i => action hs (A i)) α = valueGenerators A y := by
  apply Set.ext
  intro P
  rw [generatorMembership vals]
  simp only [valueGenerators,Set.mem_ofPred_eq,actionCriterion hs A reg]

theorem specialization (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (α : K) (atPoint : AtPoint S α) :
    (∀ i, Converges (action hs (A i))) ∧ ∃ y : I → ℂ,
      Values (fun i => action hs (A i)) α y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank A : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (valueGenerators A y) := by
  obtain ⟨conv,y,vals,rank,ideal⟩ := atPoint I (fun i => action hs (A i)) (solutions hs A reg)
  exact ⟨conv,y,vals,rank.trans (congrArg Nat.cast (actionRank hs A reg)),
    ideal.trans (congrArg Ideal.span (generatorEquality hs A reg vals))⟩

def functionGenerators {E : Type} [Field E] [Algebra K E]
    (A : I → L → RowRing S) (b : I → E) : Set (MvPolynomial I E) :=
  {P | ∃ c : I → K, (∀ j, (∑ i, c i • A i j) ∈ polynomialRows S) ∧
    P = ∑ i, C (algebraMap K E (c i)) * (X i - C (b i))}

/-- The functional part of main for effective operator vectors, over rational
functions with any extension of the constants. -/
theorem functions (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) :
    ∃ b : I → Disc.Regular embed, ∀ (E : Type) [Field E] [Algebra K E],
      letI : Algebra (Functional.Rat E) (LaurentSeries E) := CoeffExtension.rationalLaurent.toAlgebra
      letI : Algebra K (Functional.Rat E) := (Functional.constMap (K := K) (L := E)).toAlgebra
      Algebra.trdeg (Functional.Rat E) (IntermediateField.adjoin (Functional.Rat E)
        (Set.range (fun i => Functional.formalMap (K := K) (L := E) (action hs (A i))))) =
          (classRank A : Cardinal) ∧
      RingHom.ker (aeval (fun i => Functional.formalMap (K := K) (L := E) (action hs (A i)))).toRingHom =
        Ideal.span (functionGenerators A fun i => Functional.regularMap (L := E) embed (b i)) := by
  let f := fun i => action hs (A i)
  obtain ⟨J,inst,B,kernel,rel⟩ := functionalRelations hs f (solutions hs A reg)
  refine ⟨B.r,fun E field alg => ?_⟩
  let _ : Algebra (Functional.Rat E) (LaurentSeries E) := CoeffExtension.rationalLaurent.toAlgebra
  let _ : Algebra K (Functional.Rat E) := (Functional.constMap (K := K) (L := E)).toAlgebra
  obtain ⟨rank,ideal⟩ := rel E
  refine ⟨rank.trans (congrArg Nat.cast (actionRank hs A reg)),?_⟩
  have cmp (c : I → K) : (∀ j, ∑ i, c i * B.M i j = 0) ↔
      ∀ j, (∑ i, c i • A i j) ∈ polynomialRows S :=
    (kernel c).symm.trans (actionCriterion hs A reg c)
  have gen : Functional.forms B.M
      ((Functional.regularMap embed : Disc.Regular embed →+* Functional.Rat E) ∘ B.r) =
      functionGenerators A (fun i => Functional.regularMap (L := E) embed (B.r i)) := by
    apply Set.ext
    intro P
    simp only [Functional.forms,functionGenerators,Set.mem_ofPred_eq,cmp,Function.comp_apply]
  exact ideal.trans (congrArg Ideal.span gen)

end I4Base.Operators
