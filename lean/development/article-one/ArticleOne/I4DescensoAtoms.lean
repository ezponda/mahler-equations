import ArticleOne.I4DescensoOperatorRows
import Exact.RationalSpan

namespace I4Descenso
open ArticleI PowerSeries Finset Mesh
open scoped Classical
noncomputable section

variable {S : Alphabet} {J : Type} [Fintype J]

def exponents (S : Alphabet) (n : ℕ) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p : S => n.factorization p.val)

theorem exponents_index (hs : PrimeSet S) (a : S →₀ ℕ) :
    exponents S (index S a) = a := by
  ext p
  change (index S a).factorization p.val = a p
  exact indexFactor hs a p

def atomWeights (D : MvPolynomial S ℚ) (unit : IsUnit (D : MvPowerSeries S ℚ))
    (a : S →₀ ℕ) : MvPowerSeries S ℚ :=
  ↑unit.unit⁻¹ * (MvPolynomial.monomial a 1 : MvPolynomial S ℚ)

theorem atomWeights_eq (D : MvPolynomial S ℚ) (unit : IsUnit (D : MvPowerSeries S ℚ))
    (a : S →₀ ℕ) :
    (D : MvPowerSeries S ℚ) * atomWeights D unit a = (MvPolynomial.monomial a 1 : MvPolynomial S ℚ) := by
  unfold atomWeights
  have eq : (D : MvPowerSeries S ℚ) * ↑unit.unit⁻¹ = 1 := by
    calc
      _ = ((↑unit.unit : MvPowerSeries S ℚ) * ↑unit.unit⁻¹) := congrArg (· * ↑unit.unit⁻¹) unit.unit_spec.symm
      _ = _ := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  rw [← mul_assoc,eq,one_mul]

theorem unitOfConstant (D : MvPolynomial S ℚ)
    (one : MvPolynomial.constantCoeff (rationalOp D) = 1) :
    IsUnit (D : MvPowerSeries S ℚ) := by
  have v : D.coeff 0 = 1 := (algebraMap ℚ ArticleI.K).injective (by
    simpa [rationalOp,MvPolynomial.constantCoeff_eq,MvPolynomial.coeff_map] using one)
  rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.coeff_coe,v]
  exact isUnit_one

theorem atomEncoding (hs : PrimeSet S) (D : MvPolynomial S ℚ)
    (one : MvPolynomial.constantCoeff (rationalOp D) = 1)
    (g : J → Series)
    (a : J → S →₀ ℕ) (kind : J → Option BasisSeed)
    (supported : ∀ i, ((kind i).elim 0 BasisSeed.g).primeFactors ⊆ S)
    (zero : ∀ i, constantCoeff (g i) = 0)
    (act : ∀ i, applyOp S (rationalOp D) (g i) = V (index S (a i)) (seedSeries (kind i)))
    (li : LinearIndependent ArticleI.K (fun i => ArticleI.cl (g i))) :
    ∃ A : Data S J, (∀ i, embeddedInput A i = g i) ∧
      RationalBands.representedWeights S hs A.kind A.c := by
  let unit := unitOfConstant D one
  let A : Data S J := ⟨kind,fun i n => MvPowerSeries.coeff (exponents S n) (atomWeights D unit (a i)),supported⟩
  have eq (i : J) : RationalBands.fromWeights (RationalBands.primeIndex S hs)
      (fun s (_ : Unit) => A.c i s) () = atomWeights D unit (a i) := by
    apply MvPowerSeries.ext
    intro b
    change MvPowerSeries.coeff (exponents S (index S b)) (atomWeights D unit (a i)) = _
    rw [exponents_index hs]
  have forms (i : J) : embeddedInput A i = g i := by
    have e := weightEquation hs A i D (MvPolynomial.monomial (a i) 1)
      ((congrArg ((D : MvPowerSeries S ℚ)* ·) (eq i)).trans (atomWeights_eq D unit _))
    have nz : rationalOp D ≠ 0 := by
      intro h
      rw [h,map_zero] at one
      exact zero_ne_one one
    have z : constantCoeff (embeddedInput A i) = 0 := by
      rw [embeddedInput_weighted]
      exact weightedZero ..
    apply uniqueness hs nz (z.trans (zero i).symm)
    rw [e,act,rationalOp,MvPolynomial.map_monomial,map_one,applyOp]
    simp [A]
  refine ⟨A,forms,?_⟩
  intro z
  constructor
  · have il : LinearIndependent ArticleI.K (fun i => ArticleI.cl (embeddedInput A i)) := by
      simpa only [forms] using li
    convert weightsIndependent hs A il z using 1
  intro i
  have normal : D.coeff 0 = 1 := (algebraMap ℚ ArticleI.K).injective (by
    simpa [rationalOp,MvPolynomial.constantCoeff_eq,MvPolynomial.coeff_map] using one)
  refine ⟨D,MvPolynomial.monomial (a i.val) 1,by rw [normal]; exact one_ne_zero,?_⟩
  have read : RationalBands.fromWeights (RationalBands.primeIndex S hs)
      (RationalBands.typeRow A.kind A.c z) i = atomWeights D unit (a i.val) := eq i.val
  rw [read,atomWeights_eq]

theorem atomDescription {f : Series} (atom : f ∈ integralAtoms) :
    ∃ (d : ℕ) (kind : Option BasisSeed), 0 < d ∧ f = V d (seedSeries kind) := by
  obtain ⟨d,pos,g,eq,kind⟩ := atom
  rcases kind with h|⟨m,hm,k,i,h⟩
  · exact ⟨d,none,pos,eq.trans (congrArg (V d) h)⟩
  · exact ⟨d,some ⟨m,i,k⟩,pos,eq.trans (congrArg (V d) h)⟩

/-- Rational atom reduction with all seed conductors and dilations in the alphabet. -/
theorem atomCover {I : Type} [Fintype I] (f : I → Series) (mem : ∀ i, f i ∈ operatorSeries) :
    ∃ (T : Alphabet) (J : Type) (_ : Fintype J) (A : Data T J) (hs : PrimeSet T),
      2 ≤ T.card ∧ RationalBands.representedWeights T hs A.kind A.c ∧
        ∀ i, ArticleI.cl (f i) ∈ Submodule.span ArticleI.K
          (Set.range (fun j => ArticleI.cl (embeddedInput A j))) := by
  choose S Ssol using mem
  let U := univ.biUnion S
  have up : PrimeSet U := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (Ssol i).1 p hi
  have sol (i : I) : SolutionOn U (f i) :=
    widenSolution (subset_biUnion_of_mem S (mem_univ i)) up (Ssol i)
  obtain ⟨L,lt,g,gsol,rat,_,fspan⟩ := rationalSublist up sol
  obtain ⟨D,J,jt,h,one,atoms,li,gspan⟩ := atomSublist up gsol rat
  choose d kind pos desc using fun i => atomDescription (atoms i).2
  let H := fun i => ((kind i).elim 0 BasisSeed.g).primeFactors
  let V := U ∪ univ.biUnion (fun i => (d i).primeFactors) ∪ univ.biUnion H
  let T := insert 2 (insert 3 V)
  have inclV : V ⊆ T := by
    intro t ht
    exact mem_insert_of_mem (mem_insert_of_mem ht)
  have incl : U ⊆ T := fun _ h => inclV (mem_union_left _ (mem_union_left _ h))
  have ds (i : J) : (d i).primeFactors ⊆ T := fun p hp =>
    inclV (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)))
  have ks (i : J) : H i ⊆ T := fun p hp =>
    inclV (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩))
  have prime : PrimeSet T := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact Nat.prime_two
    rcases mem_insert.mp hp with rfl|hp
    · exact Nat.prime_three
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · exact up p hp
      · obtain ⟨i,_,pi⟩ := mem_biUnion.mp hp
        exact Nat.prime_of_mem_primeFactors pi
    · obtain ⟨i,_,pi⟩ := mem_biUnion.mp hp
      exact Nat.prime_of_mem_primeFactors pi
  have many : 2 ≤ T.card := by
    have sub : ({2,3} : Finset ℕ) ⊆ T := by simp [T,Finset.insert_subset_iff]
    simpa using card_le_card sub
  choose a ae using fun i => indexCovers prime (pos i) (ds i)
  let D' := MvPolynomial.rename (includePrime incl) D
  have widened : rationalOp D' = widen incl (rationalOp D) := by
    unfold D' rationalOp widen
    rw [MvPolynomial.map_rename]
  have one' : MvPolynomial.constantCoeff (rationalOp D') = 1 := by
    rw [widened,widen,MvPolynomial.constantCoeff_rename,one]
  have acts (i : J) : applyOp T (rationalOp D') (h i) = ArticleI.V (index T (a i)) (seedSeries (kind i)) := by
    rw [widened,widenAction up prime incl _ (atoms i).1,ae i]
    exact desc i
  obtain ⟨A,form,ratA⟩ := atomEncoding prime D' one' h a kind ks (fun i => (atoms i).1) acts li
  refine ⟨T,J,jt,A,prime,many,ratA,?_⟩
  intro i
  apply (Submodule.span_le.mpr ?_) (fspan i)
  rintro _ ⟨k,rfl⟩
  have e : (fun j => ArticleI.cl (embeddedInput A j)) = ArticleI.cl ∘ h := by
    funext j
    rw [form]
    rfl
  rw [e]
  exact gspan k

end
end I4Descenso
