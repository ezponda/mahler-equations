import ArticleOne.I4DescensoBandSchedule
import ArticleOne.I4DescensoOperatorRotation
import PrimitiveReduction

namespace I4Descenso
open ArticleI PowerSeries Finset Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type}

/-- Rational input columns regarded as series over the operator coefficient field. -/
def embeddedInput {S : Alphabet} {J : Type} (A : Data S J) (i : J) : Series :=
  PowerSeries.map (algebraMap ℚ ArticleI.K) (input A.columns i)

def weightedSeries (S : Alphabet) (c : ℕ → ArticleI.K) (h : Series) : Series :=
  PowerSeries.mk fun n => ∑ s ∈ Plan.allowed S n, c s * PowerSeries.coeff n (V s h)

def weightArray (S : Alphabet) (c : ℕ → ArticleI.K) : RowRing S :=
  fun a => c (index S a)

theorem weightedRow (hs : PrimeSet S) {y : ℕ} (hy : PrimitiveIndex S y)
    (c : ℕ → ArticleI.K) (h : Series) :
    profile S y (weightedSeries S c h) =
      weightArray S c * profile S y h := by
  apply MvPowerSeries.ext
  intro b
  rw [profileCoeff,weightedSeries,PowerSeries.coeff_mk,MvPowerSeries.coeff_mul]
  let n := index S b*y
  let T := (Plan.allowed S n).filter (· ∣ n)
  have read : (∑ s ∈ Plan.allowed S n, c s * PowerSeries.coeff n (V s h)) =
      ∑ s ∈ T, c s * PowerSeries.coeff n (V s h) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro s mem out
    have nd : ¬ s ∣ n := fun dv => out (mem_filter.mpr ⟨mem,dv⟩)
    simp [V,PowerSeries.coeff_mk,nd]
  change (∑ s ∈ Plan.allowed S n, c s * PowerSeries.coeff n (V s h)) = _
  rw [read]
  symm
  apply sum_bij (fun ab _ => index S ab.1)
  · intro ab hab
    have e := mem_antidiagonal.mp hab
    have dv : index S ab.1 ∣ n := (profileDivides hs hy _ _).mpr (le_of_add_le_left e.le)
    have pos := indexPos hs ab.1
    have sm : (index S ab.1).primeFactors ⊆ S := RationalBands.primeIndex_supported S hs ab.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.mul_pos (indexPos hs b) hy.1) dv)),pos,sm⟩,dv⟩
  · intro a ha b hb eq
    have left := indexInj hs eq
    have right : a.2 = b.2 := by
      have ea := mem_antidiagonal.mp ha
      have eb := mem_antidiagonal.mp hb
      exact add_left_cancel (ea.trans (left ▸ eb.symm))
    exact Prod.ext left right
  · intro s hsT
    obtain ⟨mem,dv⟩ := mem_filter.mp hsT
    obtain ⟨sp,sm⟩ := (mem_filter.mp mem).2
    obtain ⟨a,rfl⟩ := indexCovers hs sp sm
    have le : a ≤ b := (profileDivides hs hy a b).mp dv
    exact ⟨(a,b-a),mem_antidiagonal.mpr (add_tsub_cancel_of_le le),rfl⟩
  · intro ab hab
    have e := mem_antidiagonal.mp hab
    have div : n = index S ab.1*(index S ab.2*y) := by
      change index S b*y = _
      rw [← e,indexAdd,mul_assoc]
    have dvd : index S ab.1 ∣ n := ⟨_,div⟩
    rw [profileCoeff,V,PowerSeries.coeff_mk,ite_eq_left dvd,div,Nat.mul_div_cancel_left _ (indexPos hs ab.1)]
    rfl

theorem weightedZero (S : Alphabet) (c : ℕ → ArticleI.K) (h : Series) :
    PowerSeries.constantCoeff (weightedSeries S c h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,weightedSeries,PowerSeries.coeff_mk]
  apply sum_eq_zero
  intro a ha
  have sp := (mem_filter.mp ha).2.1
  have lt := mem_range.mp (mem_filter.mp ha).1
  omega

theorem polynomialWeighted (hs : PrimeSet S) (D : MvPolynomial S ArticleI.K)
    (c : ℕ → ArticleI.K) (h : Series) (hz : PowerSeries.constantCoeff h = 0)
    (read : ∀ a, c (index S a) = D.coeff a) :
    weightedSeries S c h = applyOp S D h := by
  apply profileExt hs ((weightedZero ..).trans (opNormalized D hz).symm)
  intro y hy
  rw [weightedRow hs hy,rowAction hs hy]
  congr 1
  apply MvPowerSeries.ext
  intro a
  exact read a

def seedSeries (a : Option BasisSeed) : Series :=
  a.elim (basisSeed none) (fun b => periodicSeed b.g b.k ((chosenSeeds b.g).v b.i))

theorem seedSeries_mem (a : Option BasisSeed) : seedSeries a ∈ seedSpace := by
  cases a with
  | none => exact seedMem _
  | some a => exact rationalSeedSpace (((chosenSeeds a.g).good a.k).2.1 a.i).1

theorem seedWeight (A : Data S I) (i : I) (s n : ℕ) (sp : 0 < s) :
    algebraMap ℚ ArticleI.K (PowerSeries.coeff n (inputSeed A.columns i s)) =
      algebraMap ℚ ArticleI.K (A.c i s) * PowerSeries.coeff n (V s (seedSeries (A.kind i))) := by
  cases kind : A.kind i with
  | none =>
    have pulse : basisSeed none = (PowerSeries.X : Series) := by
      ext k
      simp [basisSeed,seedSequence,impulseSeed]
    rw [inputSeed]
    simp only [Data.columns,kind,Option.elim_none,ite_true,mul_one,PowerSeries.coeff_monomial,
      seedSeries,pulse,V,PowerSeries.coeff_mk,PowerSeries.coeff_X]
    by_cases ne : n = s
    · subst n
      simp [Nat.div_self sp]
    by_cases dv : s ∣ n
    · have h : n/s ≠ 1 := fun e => ne (by
        have eq := Nat.div_mul_cancel dv
        rw [e,one_mul] at eq
        exact eq.symm)
      simp [ne,dv,h]
    · simp [ne,dv]
  | some a =>
    have c (t : ZMod a.g) : algebraMap ℚ ArticleI.K (a.entry t) =
        zeroExtension ((chosenSeeds a.g).v a.i) t := by
      apply embed.injective
      change embed (a.entry t : ArticleI.K) = _
      rw [map_ratCast]
      exact a.cast t
    rw [inputSeed]
    simp only [Data.columns,kind,Option.elim_some,NeZero.ne a.g,ite_false,periodic,
      PowerSeries.coeff_mk,seedSeries,V,periodicCoeff]
    split
    · split <;> simp [map_mul,map_pow,map_natCast,c,mul_left_comm,mul_comm]
    · simp

theorem embeddedInput_weighted (A : Data S I) (i : I) :
    embeddedInput A i = weightedSeries S (fun s => algebraMap ℚ ArticleI.K (A.c i s))
      (seedSeries (A.kind i)) := by
  apply PowerSeries.ext
  intro n
  rw [embeddedInput,PowerSeries.coeff_map,input,PowerSeries.coeff_mk,weightedSeries,
    PowerSeries.coeff_mk,map_sum]
  apply sum_congr rfl
  intro s hs
  exact seedWeight A i s n (mem_filter.mp hs).2.1

theorem weightEquation (hs : PrimeSet S) (A : Data S I) (i : I)
    (D N : MvPolynomial S ℚ)
    (eq : (D : MvPowerSeries S ℚ) *
      RationalBands.fromWeights (RationalBands.primeIndex S hs) (fun s (_ : Unit) => A.c i s) () = N) :
    applyOp S (rationalOp D) (embeddedInput A i) =
      applyOp S (rationalOp N) (seedSeries (A.kind i)) := by
  let c := fun s => algebraMap ℚ ArticleI.K (A.c i s)
  let h := seedSeries (A.kind i)
  have read : weightArray S c = MvPowerSeries.map (algebraMap ℚ ArticleI.K)
      (RationalBands.fromWeights (RationalBands.primeIndex S hs) (fun s (_ : Unit) => A.c i s) ()) := by
    apply MvPowerSeries.ext
    intro a
    rw [MvPowerSeries.coeff_map]
    rfl
  have ce (P : MvPolynomial S ℚ) :
      MvPowerSeries.map (algebraMap ℚ ArticleI.K) (P : MvPowerSeries S ℚ) =
        (rationalOp P : RowRing S) := by
    apply MvPowerSeries.ext
    intro a
    rw [MvPowerSeries.coeff_map,MvPolynomial.coeff_coe,MvPolynomial.coeff_coe,
      rationalOp,MvPolynomial.coeff_map]
  have e := congrArg (MvPowerSeries.map (algebraMap ℚ ArticleI.K)) eq
  rw [map_mul,ce,← read,ce] at e
  have hz : constantCoeff h = 0 := (seedSpaceAllowed (seedSeries_mem _)).1
  rw [embeddedInput_weighted]
  refine profileExt hs ?_ ?_
  · rw [opNormalized _ (weightedZero S c h),opNormalized _ hz]
  · intro y hy
    rw [rowAction hs hy,rowAction hs hy,weightedRow hs hy,← mul_assoc,e]

theorem inputSolution [Fintype I] (hs : PrimeSet S) (A : Data S I)
    (represented : RationalBands.representedWeights S hs A.kind A.c) (i : I) :
    SolutionOn S (embeddedInput A i) := by
  obtain ⟨D,N,regular,eq⟩ := (represented i).2 ⟨i,rfl⟩
  have act := weightEquation hs A i D N eq
  have nz : rationalOp D ≠ 0 := by
    intro z
    apply regular
    have e := congrArg (fun P : MvPolynomial S ArticleI.K => P.coeff 0) z
    rw [rationalOp,MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at e
    exact (map_eq_zero_iff (algebraMap ℚ ArticleI.K) (algebraMap ℚ ArticleI.K).injective).mp e
  have zero : constantCoeff (embeddedInput A i) = 0 := by
    rw [embeddedInput_weighted]
    exact weightedZero ..
  exact ⟨hs,zero,rationalOp D,nz,act.symm ▸
    allowedOp hs (rationalOp N) (seedSpaceAllowed (seedSeries_mem _))⟩

theorem weightedSum {J : Type} [Fintype J] (S : Alphabet)
    (u : J → ArticleI.K) (c : J → ℕ → ArticleI.K) (h : Series) :
    (∑ j, u j • weightedSeries S (c j) h) =
      weightedSeries S (fun s => ∑ j, u j*c j s) h := by
  apply PowerSeries.ext
  intro n
  simp only [map_sum,PowerSeries.coeff_smul,weightedSeries,PowerSeries.coeff_mk,
    smul_eq_mul,mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem weightsIndependent (hs : PrimeSet S) [Fintype I] (A : Data S I)
    (li : LinearIndependent ArticleI.K (fun i => ArticleI.cl (embeddedInput A i))) (z : I) :
    RationalBands.IndependentModuloPolynomials
      (RationalBands.fromWeights (RationalBands.primeIndex S hs)
        (RationalBands.typeRow A.kind A.c z)) := by
  let J := {i // A.kind i = A.kind z}
  intro u nz P eq
  let h := seedSeries (A.kind z)
  let c := fun j : J => fun s => algebraMap ℚ ArticleI.K (A.c j.val s)
  let U := fun j => algebraMap ℚ ArticleI.K (u j)
  have read (a : S →₀ ℕ) :
      ∑ j : J, U j*c j (index S a) = (rationalOp P).coeff a := by
    have e := congrArg (MvPowerSeries.coeff a) eq
    rw [MvPolynomial.coeff_coe] at e
    unfold RationalBands.linearCombination at e
    rw [map_sum] at e
    simp only [MvPowerSeries.coeff_smul] at e
    change P.coeff a = ∑ j : J, u j*A.c j.val (index S a) at e
    rw [rationalOp,MvPolynomial.coeff_map,e,map_sum]
    simp only [U,c,map_mul]
  have lift (j : J) : embeddedInput A j.val = weightedSeries S (c j) h := by
    rw [embeddedInput_weighted,j.property]
  have total : (∑ j : J, U j • embeddedInput A j.val) =
      applyOp S (rationalOp P) h := by
    simp only [lift]
    rw [weightedSum]
    exact polynomialWeighted hs _ _ _ (seedSpaceAllowed (seedSeries_mem _)).1 read
  have allowed := allowedOp hs (rationalOp P) (seedSpaceAllowed (seedSeries_mem (A.kind z)))
  have remainder : applyOp S (rationalOp P) h ∈ ArticleI.rational := by
    obtain ⟨_,N,D,regular,_⟩ := allowed
    exact ⟨N,D,regular⟩
  have relation : ∑ j : J, U j • ArticleI.cl (embeddedInput A j.val) = 0 := by
    simp_rw [← map_smul]
    rw [← map_sum,total]
    exact (Submodule.Quotient.mk_eq_zero ArticleI.rational).mpr remainder
  have sub := li.comp (fun j : J => j.val) Subtype.val_injective
  have vanished := (Fintype.linearIndependent_iff.mp sub) U relation
  apply nz
  funext j
  exact (map_eq_zero_iff (algebraMap ℚ ArticleI.K) (algebraMap ℚ ArticleI.K).injective).mp (vanished j)

end
end I4Descenso
