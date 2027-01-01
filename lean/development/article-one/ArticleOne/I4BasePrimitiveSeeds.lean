import ArticleOne.I4BaseJointSeedBox
import ArticleOne.I4BaseOperators
import ArticleOne.I4BaseValuationGenerating
import ArticleOne.I4DescensoRotationAction
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section
namespace I4Base.PrimitiveSeeds
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
open I4Descenso.PrintedRotation (labelPrimes labelPrimes_prime)

variable {S : Alphabet} {L : Labels}

/-- The historical label is a primitive character with its positive
conductor and nonnegative weight. Its coefficients are those of H in R4. -/
theorem characterCoeff (a : Label) (n : ℕ) :
    PowerSeries.coeff n (basisSeed (some a)) =
      if n = 0 then 0 else (n : K) ^ a.weight * a.χ (n : ZMod a.level) := by
  simp only [basisSeed,seed,PowerSeries.coeff_mk,seedSequence,labelValue]

theorem conductorOneCoeff (a : Label) (one : a.level = 1) (n : ℕ) :
    PowerSeries.coeff n (basisSeed (some a)) = if n = 0 then 0 else (n : K) ^ a.weight := by
  rw [characterCoeff]
  have h : (n : ZMod a.level) = 1 := by rw [one]; exact Subsingleton.elim _ _
  rw [h,map_one,mul_one]

private theorem seedUnit_rescale (c : ℕ →* K) :
    seedUnit S c = MvPowerSeries.rescale (fun p : S => c p.val) (Valuation.geometricRow S) := by
  ext1 a
  rw [MvPowerSeries.coeff_rescale]
  change c (index S a) = (a.prod fun p k => c p.val ^ k) * 1
  rw [mul_one,index,map_prod]
  simp only [map_pow,Finsupp.prod_pow]

private theorem rescale_X (c : S → K) (p : S) :
    MvPowerSeries.rescale c (MvPowerSeries.X p) = MvPowerSeries.C (c p) * MvPowerSeries.X p := by
  ext1 a
  rw [MvPowerSeries.coeff_rescale,MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X]
  by_cases h : a = Finsupp.single p 1
  · subst a
    simp
  · simp [h]

/-- The factor on the row prime to S is y^k χ(y). Multiplying by the
product of the printed linear denominators removes the other factor. -/
theorem characterRow (hs : PrimeSet S) (a : Label) (y : Indices S) :
    (∏ p : S, (1 - MvPowerSeries.C ((p.val : K) ^ a.weight * a.χ (p.val : ZMod a.level)) *
      MvPowerSeries.X p)) * profile S y (basisSeed (some a)) =
        MvPowerSeries.C ((y.val : K) ^ a.weight * a.χ (y.val : ZMod a.level)) := by
  have geom : (∏ p : S, (1 - MvPowerSeries.X p)) * Valuation.geometricRow S = 1 := by
    have read := Valuation.geometricDenominator_clear (S := S)
    change coeToMvPowerSeries.ringHom (∏ p : S, (1 - X p)) * Valuation.geometricRow S = 1 at read
    rw [map_prod] at read
    simpa only [map_sub,map_one,coeToMvPowerSeries.ringHom_apply,coe_X] using read
  have eq := congrArg (MvPowerSeries.rescale (fun p : S => a.sequence p.val)) geom
  simp only [map_mul,map_prod,map_sub,map_one,rescale_X,← seedUnit_rescale] at eq
  rw [basisSeed,seedShape hs,seedSequence,← mul_assoc]
  simpa only [labelValue,one_mul] using
    congrArg (fun u => u * MvPowerSeries.C (a.sequence y.val)) eq

theorem impulseRow (hs : PrimeSet S) (y : Indices S) :
    profile S y (basisSeed none) = MvPowerSeries.C (if y.val = 1 then 1 else 0) := by
  rw [basisSeed,seedShape hs,seedSequence]
  have e : seedUnit S impulse = 1 := by
    ext1 a
    change impulse (index S a) = _
    rw [MvPowerSeries.coeff_one]
    have z : index S a = 1 ↔ a = 0 := by
      have h : index S (0 : S →₀ ℕ) = 1 := by simp [index]
      rw [← h]
      exact (indexInj hs).eq_iff
    simp [impulse,z]
  rw [e,one_mul]
  rfl

/-- All operator series are allowed as coefficients here. The label map
is an embedding, so repetitions have already been collected. -/
theorem formalRowsFree {ι : Type} [Fintype ι] (hs : PrimeSet S) (label : ι ↪ Option Label)
    (B : ι → RowRing S)
    (h : ∀ y : Indices S, ∑ i, B i * profile S y (basisSeed (label i)) = 0) :
    ∀ i, B i = 0 :=
  primitiveFree hs label B h

theorem rowLinearIndependent {ι : Type} [Fintype ι] (hs : PrimeSet S) (label : ι ↪ Option Label) :
    LinearIndependent (RowRing S) (fun i (y : Indices S) => profile S y (basisSeed (label i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro B zero
  apply formalRowsFree hs label B
  intro y
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun zero y

theorem action_injective (hs : PrimeSet S) :
    Function.Injective (Operators.action (L := L) hs) := by
  intro B D eq
  have h (y : Indices S) :
      ∑ j : L, (B j - D j) * profile S y (basisSeed j.val) = 0 := by
    have read := congrArg (profile S y.val) eq
    simp only [Operators.action,map_sum,operateRow_profile hs _ _ y.property] at read
    simpa only [sub_mul,sum_sub_distrib,sub_eq_zero] using read
  funext j
  exact sub_eq_zero.mp (formalRowsFree hs ⟨Subtype.val,Subtype.val_injective⟩ _ h j)

/-- Expand the rational right-hand side and keep the conductor primes of
every chosen label, in addition to the original operator primes. -/
theorem decomposition (hs : PrimeSet S) {R : Series} (hr : AllowedRHS R) :
    ∃ (T : Alphabet) (L : Labels) (_ : S ⊆ T), PrimeSet T ∧
      (∀ j : L, labelPrimes j.val ⊆ T) ∧
      ∃ N : L → MvPolynomial T K, R = expression T L N := by
  obtain ⟨D,L,hd,expand⟩ := finiteExpression (rationalSeedSpace hr)
  let C := L.biUnion labelPrimes
  let T := (S ∪ D) ∪ C
  have hc : PrimeSet C := by
    intro p hp
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hp
    exact labelPrimes_prime a p ha
  have ht := primeUnion (primeUnion hs hd) hc
  exact ⟨T,L,subset_union_left.trans subset_union_left,ht,
    fun j => (subset_biUnion_of_mem labelPrimes j.property).trans subset_union_right,
    expand T L ht (subset_union_right.trans subset_union_left) Subset.rfl⟩

/-- A formal quotient by P exists exactly when A/P has a denominator
nonzero at the origin. No hypothesis on P(0) is used. -/
theorem regularQuotient_iff (P A : MvPolynomial S K) :
    (∃ B : RowRing S, RegularOperator S B ∧ (P : RowRing S) * B = A) ↔
      ∃ D : MvPolynomial S K, constantCoeff D = 1 ∧ P ∣ D * A := by
  constructor
  · rintro ⟨B,_,eq⟩
    exact localMultiplier ⟨B,eq.symm⟩
  · rintro ⟨D,one,N,eq⟩
    have unit : IsUnit (D : RowRing S) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_coe,← constantCoeff_eq,one]
      exact isUnit_one
    obtain ⟨U,du⟩ := unit.exists_right_inv
    let B : RowRing S := U * (N : RowRing S)
    have clear : (D : RowRing S) * B = N := by dsimp only [B]; rw [← mul_assoc,du,one_mul]
    refine ⟨B,⟨N,D,one,clear⟩,unit.mul_left_cancel ?_⟩
    rw [mul_left_comm,clear,← MvPolynomial.coe_mul,← MvPolynomial.coe_mul,eq]

theorem scalarForm (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    (A : L → MvPolynomial S K) (f : Series) :
    (PowerSeries.constantCoeff f = 0 ∧ applyOp S P f = expression S L A) ↔
      ∃ B : L → RowRing S,
        (∀ j, RegularOperator S (B j) ∧ (P : RowRing S) * B j = A j) ∧
        f = Operators.action hs B := by
  constructor
  · intro sol
    have loc := (primitiveCriterion hs (⟨Subtype.val,Subtype.val_injective⟩ : L ↪ Option Label)
      A P).mp ⟨f,sol⟩
    choose B reg using fun j => (regularQuotient_iff P (A j)).mpr (loc j)
    exact ⟨B,reg,uniqueness hs hp (sol.1.trans (Operators.action_zero hs B).symm)
      (sol.2.trans (Operators.action_clear hs B P A (fun j => (reg j).2)).symm)⟩
  · rintro ⟨B,reg,rfl⟩
    exact ⟨Operators.action_zero hs B,Operators.action_clear hs B P A (fun j => (reg j).2)⟩

theorem scalarAfterEnlargement (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    {R : Series} (hr : AllowedRHS R) :
    ∃ (T : Alphabet) (L : Labels) (sub : S ⊆ T) (ht : PrimeSet T) (A : L → MvPolynomial T K),
      (∀ j : L, labelPrimes j.val ⊆ T) ∧ R = expression T L A ∧
      ∀ f, (PowerSeries.constantCoeff f = 0 ∧ applyOp S P f = R) ↔
        ∃ B : L → RowRing T,
          (∀ j, RegularOperator T (B j) ∧ (widen sub P : RowRing T) * B j = A j) ∧
          f = Operators.action ht B := by
  obtain ⟨T,L,sub,ht,conductors,A,eq⟩ := decomposition hs hr
  refine ⟨T,L,sub,ht,A,conductors,eq,fun f => ?_⟩
  have shifted : (PowerSeries.constantCoeff f = 0 ∧ applyOp S P f = R) ↔
      PowerSeries.constantCoeff f = 0 ∧ applyOp T (widen sub P) f = expression T L A := by
    constructor
    · exact fun h => ⟨h.1,(widenAction hs ht sub P h.1).trans (h.2.trans eq)⟩
    · exact fun h => ⟨h.1,(widenAction hs ht sub P h.1).symm.trans (h.2.trans eq.symm)⟩
  exact shifted.trans (scalarForm ht (widenNe sub hp) A f)

end I4Base.PrimitiveSeeds
