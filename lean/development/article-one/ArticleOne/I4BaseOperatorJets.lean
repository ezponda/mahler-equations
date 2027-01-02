import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMain
import ArticleOne.I4BaseAnalytic
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section
namespace I4Base.Operators
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

def eulerLabel (s : ℕ) : Option Label → Option Label
  | none => none
  | some a => some { a with weight := a.weight + s }

theorem eulerLabel_injective (s : ℕ) : Function.Injective (eulerLabel s) := by
  let inv : Option Label → Option Label := Option.map fun a => { a with weight := a.weight - s }
  apply Function.LeftInverse.injective (g := inv)
  intro x
  cases x with
  | none => rfl
  | some a => cases a; simp [inv,eulerLabel]

theorem eulerSeed (s : ℕ) (a : Option Label) :
    euler s (basisSeed a) = basisSeed (eulerLabel s a) := by
  apply PowerSeries.ext
  intro n
  rw [coeffEuler]
  cases a with
  | none =>
    rw [show eulerLabel s none = none from rfl, basisSeed,seedSequence,impulseSeed]
    by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X,hn,eulerLet]
  | some a =>
    simp only [basisSeed,seed,PowerSeries.coeff_mk,eulerLabel,seedSequence]
    by_cases hn : n = 0
    · simp [hn]
    simp only [hn,ite_false,labelValue,eulerLet,pow_add]
    ring

def eulerWeight (S : Alphabet) (s : ℕ) (p : S) : K := (p.val : K)^s

abbrev eulerRow (S : Alphabet) (s : ℕ) : RowRing S →ₐ[K] RowRing S :=
  MvPowerSeries.rescaleAlgHom (eulerWeight S s)

abbrev eulerPolynomial (S : Alphabet) (s : ℕ) : MvPolynomial S K →ₐ[K] MvPolynomial S K :=
  aeval fun p => C (eulerWeight S s p) * X p

theorem coeffEulerRow (s : ℕ) (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (eulerRow S s B) = (index S a : K)^s * MvPowerSeries.coeff a B := by
  rw [MvPowerSeries.rescaleAlgHom_apply,MvPowerSeries.coeff_rescale]
  congr 1
  unfold eulerWeight index Finsupp.prod
  push_cast
  rw [← Finset.prod_pow]
  symm
  rw [← Finset.prod_subset (Finset.subset_univ a.support)]
  · apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul,← pow_mul,mul_comm]
  · intro p _ h
    simp [Finsupp.notMem_support_iff.mp h]

theorem eulerPolynomial_coe (s : ℕ) (P : MvPolynomial S K) :
    eulerRow S s (P : RowRing S) = (eulerPolynomial S s P : MvPolynomial S K) := by
  let m : MvPolynomial S K →ₐ[K] RowRing S := MvPolynomial.coeToMvPowerSeries.algHom K
  have mc (P : MvPolynomial S K) : m P = (P : RowRing S) := by
    simp [m]
  have h : (eulerRow S s).comp m = m.comp (eulerPolynomial S s) := by
    apply algHom_ext
    intro p
    simp only [AlgHom.comp_apply,aeval_X,mc,MvPolynomial.coe_mul,MvPolynomial.coe_C,MvPolynomial.coe_X]
    apply MvPowerSeries.ext
    intro a
    rw [MvPowerSeries.rescaleAlgHom_apply,MvPowerSeries.coeff_rescale,
      MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X]
    by_cases he : a = Finsupp.single p 1
    · subst a
      simp [eulerWeight,Finsupp.prod_single_index]
    · simp [he]
  simpa only [AlgHom.comp_apply,mc] using DFunLike.congr_fun h P

theorem eulerRow_regular (s : ℕ) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (eulerRow S s B) := by
  obtain ⟨N,D,h,eq⟩ := reg
  refine ⟨eulerPolynomial S s N,eulerPolynomial S s D,?_,?_⟩
  · rw [constantCoeff_eq,← MvPolynomial.coeff_coe,← eulerPolynomial_coe,coeffEulerRow,
      MvPolynomial.coeff_coe,← constantCoeff_eq,h]
    simp [index]
  · simpa only [map_mul,eulerPolynomial_coe] using congrArg (eulerRow S s) eq

theorem eulerProfile (s : ℕ) (y : ℕ) (f : Series) :
    profile S y (euler s f) = (y : K)^s • eulerRow S s (profile S y f) := by
  apply MvPowerSeries.ext
  intro a
  rw [profileCoeff,coeffEuler,MvPowerSeries.coeff_smul,coeffEulerRow,profileCoeff,eulerLet,Nat.cast_mul,mul_pow]
  ring

theorem eulerOperate (hs : PrimeSet S) (s : ℕ) (B : RowRing S) (f : Series) :
    euler s (operateRow hs B f) = operateRow hs (eulerRow S s B) (euler s f) := by
  apply profileExt hs
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeffEuler,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,operateRow_zeroCoeff,operateRow_zeroCoeff,mul_zero]
  · intro y hy
    rw [eulerProfile,operateRow_profile hs _ _ hy,operateRow_profile hs _ _ hy,eulerProfile,map_mul,
      mul_smul_comm]

def transformedLabels (L : Labels) (s : I → ℕ) : Labels :=
  Finset.univ.biUnion fun i => L.image (eulerLabel (s i))

def labelEmbedding (L : Labels) (s : I → ℕ) (i : I) (j : L) : transformedLabels L s :=
  ⟨eulerLabel (s i) j.val, Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩⟩⟩

theorem labelEmbedding_injective (L : Labels) (s : I → ℕ) (i : I) :
    Function.Injective (labelEmbedding L s i) := by
  intro j k eq
  exact Subtype.ext (eulerLabel_injective (s i) (congrArg Subtype.val eq))

def transformedRows (A : I → L → RowRing S) (s : I → ℕ)
    (i : I) (j : transformedLabels L s) : RowRing S :=
  if h : ∃ k : L, labelEmbedding L s i k = j then eulerRow S (s i) (A i h.choose) else 0

@[simp] theorem transformedRows_at (A : I → L → RowRing S) (s : I → ℕ) (i : I) (j : L) :
    transformedRows A s i (labelEmbedding L s i j) = eulerRow S (s i) (A i j) := by
  unfold transformedRows
  have h : ∃ k : L, labelEmbedding L s i k = labelEmbedding L s i j := ⟨j,rfl⟩
  rw [dite_eq_left h,labelEmbedding_injective L s i h.choose_spec]

theorem transformedRows_regular (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ) :
    ∀ i j, RegularOperator S (transformedRows A s i j) := by
  intro i j
  unfold transformedRows
  split
  · exact eulerRow_regular _ (reg _ _)
  · exact ⟨0,1,by simp,by simp⟩

theorem actionEuler (hs : PrimeSet S) (A : I → L → RowRing S) (s : I → ℕ) (i : I) :
    euler (s i) (action hs (A i)) = action hs (transformedRows A s i) := by
  have eq :
      euler (s i) (action hs (A i)) =
        ∑ j : L, operateRow hs (eulerRow S (s i) (A i j)) (basisSeed (eulerLabel (s i) j.val)) := by
    apply PowerSeries.ext
    intro n
    simp only [coeffEuler,action,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← coeffEuler,eulerOperate,eulerSeed]
  rw [eq,action]
  apply Fintype.sum_of_injective (labelEmbedding L s i) (labelEmbedding_injective L s i)
  · intro j hj
    have h : ¬∃ k : L, labelEmbedding L s i k = j := hj
    rw [transformedRows,dite_eq_right h]
    change operatorSeries hs (basisSeed j.val) 0 = 0
    exact map_zero _
  · intro j
    rw [transformedRows_at]
    rfl

theorem eulerSolutions (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ) :
    ∀ i, SolutionOn S (euler (s i) (action hs (A i))) := by
  intro i
  rw [actionEuler]
  exact solutions hs _ (transformedRows_regular A reg s) i

theorem eulerMarked [ExternalInput.Evertse] (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ) {α : K} {e : ℕ}
    (mark : printedMark α e) :
    (∀ i, Converges (euler (s i) (action hs (A i)))) ∧ ∃ y : I → ℂ,
      Values (fun i => euler (s i) (action hs (A i))) α y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (classRank (transformedRows A s) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
        Ideal.span (valueGenerators (transformedRows A s) y) := by
  simpa only [actionEuler hs A s] using
    markedRank hs (transformedRows A s) (transformedRows_regular A reg s) mark

/-- In a vector supported only at the impulse coordinate the right-hand side
after clearing is a polynomial in the Taylor variable. -/
theorem impulsePolynomial (hs : PrimeSet S) (B : L → RowRing S)
    (reg : ∀ j, RegularOperator S (B j))
    (impulseOnly : ∀ j, j.val ≠ none → B j = 0) : PolynomialSolution S (action hs B) := by
  have one (j : L) : ∃ (N D : MvPolynomial S K), constantCoeff D = 1 ∧
      (D : RowRing S) * B j = N ∧ (j.val ≠ none → N = 0) := by
    by_cases h : j.val = none
    · obtain ⟨N,D,d,eq⟩ := reg j
      exact ⟨N,D,d,eq,fun hn => (hn h).elim⟩
    · exact ⟨0,1,by simp,by simp [impulseOnly j h],fun _ => rfl⟩
  choose N D hd eq support using one
  let Q : MvPolynomial S K := ∏ j, D j
  let M (j : L) := (∏ k ∈ Finset.univ.erase j, D k) * N j
  have hQ : constantCoeff Q = 1 := by simp [Q,hd]
  have clear (j : L) : (Q : RowRing S) * B j = M j := by
    have d : Q = (∏ k ∈ Finset.univ.erase j, D k) * D j :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
    rw [d,MvPolynomial.coe_mul,mul_assoc,eq,MvPolynomial.coe_mul]
  have eqM (j : L) : applyOp S (M j) (basisSeed j.val) = applyOp S (M j) PowerSeries.X := by
    by_cases h : j.val = none
    · rw [h,basisSeed,seedSequence,impulseSeed]
    · simp [M,support j h,opZero]
  have hE : expression S L M = applyOp S (∑ j, M j) PowerSeries.X := by
    -- Only additivity in the operator is needed to combine the numerators.
    let f : MvPolynomial S K →+ Series :=
      ⟨⟨fun p => applyOp S p PowerSeries.X,opZero _⟩,fun _ _ => opAdd _ _ _⟩
    change (∑ j, applyOp S (M j) (basisSeed j.val)) = f _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => eqM j)
  exact purePolynomial hs ⟨action_zero hs B,Q,∑ j, M j,by
    rw [← constantCoeff_eq,hQ]; exact one_ne_zero,(action_clear hs B Q M clear).trans hE⟩

theorem transformedImpulse (A : I → L → RowRing S) (s : I → ℕ)
    (h : ∀ i j, j.val ≠ none → A i j = 0) :
    ∀ i j, j.val ≠ none → transformedRows A s i j = 0 := by
  intro i j hj
  unfold transformedRows
  split
  · rename_i k
    have hn : k.choose.val ≠ none := by
      intro e
      apply hj
      have hh := congrArg Subtype.val k.choose_spec
      change eulerLabel (s i) k.choose.val = j.val at hh
      simpa [e,eulerLabel] using hh.symm
    rw [h i k.choose hn,map_zero]
  · rfl

theorem eulerImpulse (a3 : A3) (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ)
    (impulseOnly : ∀ i j, j.val ≠ none → A i j = 0) {α : K} (ha : InDisc α) :
    (∀ i, Converges (euler (s i) (action hs (A i)))) ∧ ∃ y : I → ℂ,
      Values (fun i => euler (s i) (action hs (A i))) α y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (classRank (transformedRows A s) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
        Ideal.span (valueGenerators (transformedRows A s) y) := by
  let B := transformedRows A s
  have br := transformedRows_regular A reg s
  have bpoly (i : I) := impulsePolynomial hs (B i) (br i) (transformedImpulse A s impulseOnly i)
  obtain ⟨conv,y,vals,rank,ideal⟩ := (a3 S hs α ha I (fun i => action hs (B i)) bpoly).1
  simp only [actionEuler hs A s]
  exact ⟨conv,y,vals,rank.trans (congrArg Nat.cast (actionRank hs B br)),
    ideal.trans (congrArg Ideal.span (generatorEquality hs B br vals))⟩

end I4Base.Operators
