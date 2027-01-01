import ArticleOne.I4DescensoRotationPartition
import ArticleOne.I4DescensoOperatorRotation
import OperatorSeriesRead
import Mathlib.RingTheory.MvPowerSeries.Rename

namespace I4Descenso.PrintedRotation
open ArticleI ArticleI.Manuscript PowerSeries Finset
open scoped Classical
noncomputable section

variable {S T : Alphabet}

theorem rescaleAllowed {g : Series} (good : AllowedRHS g) {a : K} {e : ℕ}
    (ep : 0 < e) (root : a^e = 1) : AllowedRHS (rescale a g) := by
  obtain ⟨zero,N,D,⟨d,r⟩,cycl⟩ := good
  let L : Polynomial K := Polynomial.C a*Polynomial.X
  refine ⟨?_,N.comp L,D.comp L,⟨?_,?_⟩,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,zero]
  · simpa [L,Polynomial.eval_comp] using d
  · rw [show (D.comp L : Series) = rescale a (D : Series) from (Rotation.rescalePolynomial a D).symm,
      show (N.comp L : Series) = rescale a (N : Series) from (Rotation.rescalePolynomial a N).symm,
      ← map_mul,r]
  · intro w hw
    have pole : D.eval₂ embed (embed a*w) = 0 := by
      simpa only [L,Polynomial.eval₂_comp,Polynomial.eval₂_mul,Polynomial.eval₂_C,
        Polynomial.eval₂_X] using hw
    obtain ⟨m,mp,unity⟩ := cycl _ pole
    refine ⟨e*m,Nat.mul_pos ep mp,?_⟩
    have pow_e : embed a ^ e = 1 := by rw [← map_pow,root,map_one]
    have product : (embed a*w)^(e*m) = 1 := by rw [mul_comm e m,pow_mul,unity,one_pow]
    rw [pow_mul,mul_pow,pow_e,one_mul] at product
    rw [pow_mul]
    exact product

/-- Action of the partition on the actual finite sum defining each
Taylor coefficient. -/
theorem rotationExpansion (hs : PrimeSet S) (B : RowRing S) {g : Series}
    (zero : constantCoeff g = 0) {a : K} {e : ℕ} (root : a^e = 1)
    (table : ∀ p : S, PeriodicTail e p.val) :
    rescale a (operateRow hs B g) =
      ∑ r : Cell table, operateRow hs (cellMask table r B)
        (rescale (a^(index S (representative r))) g) := by
  have cz (c : K) : constantCoeff (rescale c g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,zero]
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale,operateRow_read hs B zero,map_sum,Finset.mul_sum]
  simp_rw [operateRow_read hs _ (cz _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_eq_single (cellOf table m)]
  · rw [cellMask,coeffMask,ite_eq_left rfl]
    have ePow : a^index S (representative (cellOf table m)) = a^index S m :=
      pow_eq_of_modEq root (indexResidue table rfl)
    rw [ePow]
    have h : rescale a (V (index S m) g) = V (index S m) (rescale (a^index S m) g) :=
      Rotation.rescaleDilate (indexPos hs m) a g
    rw [← h,coeff_rescale]
    ring
  · intro r _ ne
    rw [cellMask,coeffMask,ite_eq_right ne.symm,zero_mul]
  · simp

theorem regularRowSolution (hs : PrimeSet S) {B : RowRing S} (reg : RegularOperator S B)
    {g : Series} (good : AllowedRHS g) : SolutionOn S (operateRow hs B g) := by
  obtain ⟨N,D,d,eq⟩ := reg
  have dn : D ≠ 0 := by intro h; simp [h] at d
  refine ⟨hs,operateRow_zeroCoeff _ _ _,D,dn,?_⟩
  rw [operateRow_polynomial_mul,eq,operateRow_polynomial hs _ good.1]
  exact allowedOp hs N good

theorem regularRepresentation {f : Series} (sol : SolutionOn S f) :
    ∃ B : RowRing S, RegularOperator S B ∧ ∃ g : Series, AllowedRHS g ∧
      operateRow sol.1 B g = f := by
  obtain ⟨D,d,eq⟩ := commonOperator (ι := Unit) sol.1 (f := fun _ => f) (fun _ => sol)
  let c := (MvPolynomial.constantCoeff D)⁻¹
  have unit : IsUnit (D : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq]
    exact isUnit_iff_ne_zero.mpr d
  obtain ⟨u,hu⟩ := unit
  let B : RowRing S := ↑u⁻¹
  have inv : B*(D : RowRing S) = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨B,⟨MvPolynomial.C c,c • D,?_,?_⟩,_,eq (),?_⟩
  · rw [MvPolynomial.constantCoeff_eq,MvPolynomial.coeff_smul,smul_eq_mul,← MvPolynomial.constantCoeff_eq]
    exact inv_mul_cancel₀ d
  · rw [MvPolynomial.coe_smul,MvPolynomial.coe_C,smul_mul_assoc,mul_comm (D : RowRing S),inv,
      MvPowerSeries.smul_eq_C_mul,mul_one]
  · exact operateRow_from_inverse sol.1 D B inv sol.2.1 rfl

def widenSymbol (incl : S ⊆ T) (B : RowRing S) : RowRing T :=
  MvPowerSeries.rename (includePrime incl) B

theorem widenSymbol_regular (incl : S ⊆ T) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator T (widenSymbol incl B) := by
  obtain ⟨N,D,d,eq⟩ := reg
  refine ⟨widen incl N,widen incl D,?_,?_⟩
  · simpa [widen] using d
  · simp only [widenSymbol,widen]
    rw [← MvPowerSeries.rename_coe,← MvPowerSeries.rename_coe,← map_mul,eq]

theorem widenOperate (hs : PrimeSet S) (ht : PrimeSet T) (incl : S ⊆ T)
    {B : RowRing S} (reg : RegularOperator S B) {g : Series} (zero : constantCoeff g = 0) :
    operateRow ht (widenSymbol incl B) g = operateRow hs B g := by
  obtain ⟨N,D,d,eq⟩ := reg
  have dn : D ≠ 0 := by intro h; simp [h] at d
  have widenEq : (widen incl D : RowRing T)*widenSymbol incl B = (widen incl N : RowRing T) := by
    simp only [widenSymbol,widen]
    rw [← MvPowerSeries.rename_coe,← MvPowerSeries.rename_coe,← map_mul,eq]
  apply uniqueness ht (widenNe incl dn)
    ((operateRow_zeroCoeff ..).trans (operateRow_zeroCoeff ..).symm)
  rw [operateRow_polynomial_mul,widenEq,operateRow_polynomial ht _ zero,
    widenAction hs ht incl D (operateRow_zeroCoeff ..),operateRow_polynomial_mul,eq,
    operateRow_polynomial hs _ zero,widenAction hs ht incl N zero]

theorem operateRightSum (hs : PrimeSet S) {I : Type} [Fintype I] (B : RowRing S)
    (f : I → Series) :
    operateRow hs B (∑ i, f i) = ∑ i, operateRow hs B (f i) := by
  apply profileExt hs
  · simp [operateRow_zeroCoeff]
  · intro y hy
    rw [operateRow_profile hs _ _ hy,map_sum,map_sum,mul_sum]
    exact sum_congr rfl fun i _ => (operateRow_profile hs _ _ hy).symm

theorem operateRightPolynomial (hs : PrimeSet S) (P : MvPolynomial S K)
    (B : RowRing S) (g : Series) :
    operateRow hs B (applyOp S P g) = operateRow hs ((P : RowRing S)*B) g := by
  apply profileExt hs
  · simp [operateRow_zeroCoeff]
  · intro y hy
    rw [operateRow_profile hs _ _ hy,operateRow_profile hs _ _ hy,rowAction hs hy]
    ring

def labelPrimes (j : Option Label) : Alphabet :=
  j.elim ∅ (fun h => h.level.primeFactors)

theorem labelPrimes_prime (j : Option Label) : PrimeSet (labelPrimes j) := by
  cases j with
  | none => simp [labelPrimes,PrimeSet]
  | some h => exact fun p hp => (Nat.mem_primeFactors.mp hp).1

/-- Regular operator symbols for the rotated series in one enlarged
alphabet, expressed on the finite labels of the manuscript. -/
theorem rotatedSymbols (hs : PrimeSet S) {B : RowRing S} (reg : RegularOperator S B)
    {g : Series} (good : AllowedRHS g) {a : K} {e : ℕ} (ep : 0 < e) (root : a^e = 1) :
    ∃ (T : Alphabet) (L : Labels) (_ : S ⊆ T) (ht : PrimeSet T) (C : L → RowRing T),
      (∀ j : L, labelPrimes j.val ⊆ T) ∧ (∀ j, RegularOperator T (C j)) ∧
      rescale a (operateRow hs B g) = ∑ j : L, operateRow ht (C j) (basisSeed j.val) := by
  let _ : NeZero e := ⟨ep.ne'⟩
  let table (p : S) := Classical.choice (periodicTail e p.val)
  let B' (r : Cell table) := cellMask table r B
  let g' (r : Cell table) := rescale (a^index S (representative r)) g
  have good' (r : Cell table) : AllowedRHS (g' r) := by
    apply rescaleAllowed good ep
    rw [← pow_mul,mul_comm,pow_mul,root,one_pow]
  choose D M d using fun r => finiteExpression (rationalSeedSpace (good' r))
  let L := univ.biUnion M
  let T := (S ∪ univ.biUnion D) ∪ L.biUnion labelPrimes
  have hD : PrimeSet (univ.biUnion D) := by
    intro p hp
    obtain ⟨r,_,h⟩ := mem_biUnion.mp hp
    exact (d r).1 p h
  have hL : PrimeSet (L.biUnion labelPrimes) := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact labelPrimes_prime j p hj
  have ht : PrimeSet T := primeUnion (primeUnion hs hD) hL
  have incl : S ⊆ T := subset_union_left.trans subset_union_left
  choose N eq using fun r => (d r).2 T L ht
    (((subset_biUnion_of_mem D (mem_univ r)).trans subset_union_right).trans subset_union_left)
    (subset_biUnion_of_mem M (mem_univ r))
  let row (r : Cell table) (j : L) : RowRing T :=
    (N r j : RowRing T)*widenSymbol incl (B' r)
  have read (r : Cell table) : operateRow hs (B' r) (g' r) =
      ∑ j : L, operateRow ht (row r j) (basisSeed j.val) := by
    rw [← widenOperate hs ht incl (cellMask_regular table r reg) (good' r).1,
      eq r,expression,operateRightSum]
    exact sum_congr rfl fun j _ => operateRightPolynomial ht _ _ (basisSeed j.val)
  let C (j : L) := ∑ r, row r j
  refine ⟨T,L,incl,ht,C,fun j => (subset_biUnion_of_mem labelPrimes j.property).trans
    subset_union_right,?_,?_⟩
  · intro j
    simpa only [C,one_smul] using regularLinear (fun r => row r j)
      (fun r => regularMulPoly _ (widenSymbol_regular incl (cellMask_regular table r reg))) (fun _ => 1)
  · rw [rotationExpansion hs B good.1 root table]
    change (∑ r, operateRow hs (B' r) (g' r)) = _
    simp_rw [read]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact (map_sum (ArticleI.Manuscript.operatorSeries ht (basisSeed j.val)) _ _).symm

theorem solutionRescale {f : Series} (sol : SolutionOn S f)
    {a : K} {e : ℕ} (ep : 0 < e) (root : a^e = 1) :
    ∃ T : Alphabet, S ⊆ T ∧ SolutionOn T (rescale a f) := by
  obtain ⟨B,reg,g,good,eq⟩ := regularRepresentation sol
  obtain ⟨T,L,incl,ht,C,_,regular,identity⟩ := rotatedSymbols sol.1 reg good ep root
  refine ⟨T,incl,?_⟩
  rw [← eq,identity]
  apply (familyIff ht _).mp
  exact (family ht).sum_mem fun j _ => (familyIff ht _).mpr
    (regularRowSolution ht (regular j) (seedSpaceAllowed (seedMem j.val)))

end
end I4Descenso.PrintedRotation
