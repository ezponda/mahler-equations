import ArticleOne.I4DispersaPascalJets

noncomputable section
namespace I4Dispersa
open ArticleI ArticleI.Manuscript I4Base Finset
open scoped Classical

abbrev PrimeAlphabet := {T : Alphabet // PrimeSet T ∧ T.Nonempty}

private def primeInclusion {T S : Alphabet} (sub : T ⊆ S) : T ↪ S :=
  ⟨includePrime sub, fun _ _ e => Subtype.ext (congrArg (fun p : S => p.val) e)⟩

private theorem pascalOnMap {T S : Alphabet} (sub : T ⊆ S) {f : Series}
    (hf : PascalOn (S := T) univ f) :
    PascalOn (univ.map (primeInclusion sub)) f := by
  refine ⟨hf.1,?_⟩
  rw [sum_map]
  exact hf.2

/-- All orders over all nonempty finite prime sets, with a single logarithmic-gap
invocation for the union of alphabets in each finite test. -/
theorem sparsePascalFamily (logs : AllPrimeLogs) (f : PrimeAlphabet → Series)
    (hf : ∀ T, PascalOn (S := T.val) univ (f T)) (x : K) (hx : InDisc x) :
    AlgebraicIndependent K (fun i : PrimeAlphabet × ℕ =>
      iteratedDeriv i.2 (germ (f i.1)) (embed x)) := by
  apply algebraicIndependent_of_finite_type
  intro q hq
  let F : Finset PrimeAlphabet := hq.toFinset.image Prod.fst
  let S : Alphabet := F.biUnion Subtype.val
  have hs : PrimeSet S := by
    intro p hp
    obtain ⟨T,_,mem⟩ := mem_biUnion.mp hp
    exact T.property.1 p mem
  have sub (T : F) : T.val.val ⊆ S := subset_biUnion_of_mem _ T.property
  let T (i : F) : Finset S := univ.map (primeInclusion (sub i))
  have ne (i : F) : (T i).Nonempty := by
    obtain ⟨p,hp⟩ := i.val.property.2
    exact ⟨_,mem_map.mpr ⟨⟨p,hp⟩,mem_univ _,rfl⟩⟩
  have member (i : F) (p : S) : p ∈ T i ↔ p.val ∈ i.val.val := by
    constructor
    · intro h
      obtain ⟨r,_,e⟩ := mem_map.mp h
      rw [← e]
      exact r.property
    · intro h
      exact mem_map.mpr ⟨⟨p.val,h⟩,mem_univ _,Subtype.ext rfl⟩
  have inj : Function.Injective T := by
    intro i j e
    apply Subtype.ext
    apply Subtype.ext
    ext p
    constructor
    · intro a
      let p' : S := ⟨p,sub i a⟩
      exact (member j p').mp (e ▸ (member i p').mpr a)
    · intro a
      let p' : S := ⟨p,sub j a⟩
      exact (member i p').mp (e.symm ▸ (member j p').mpr a)
  let m := hq.toFinset.sup Prod.snd + 1
  let k (i : q) : F × Fin m :=
    (⟨i.val.1,mem_image_of_mem _ (hq.mem_toFinset.mpr i.property)⟩,
      ⟨i.val.2,Nat.lt_succ_of_le (le_sup (f:=Prod.snd) (hq.mem_toFinset.mpr i.property))⟩)
  have ki : Function.Injective k := by
    intro i j e
    exact Subtype.ext (Prod.ext (congrArg (fun z : F × Fin m => z.1.val) e)
      (congrArg (fun z : F × Fin m => z.2.val) e))
  have ai := jointPureDerivOfLogs hs (logs S hs) T ne inj (fun i => f i.val)
    (fun i => pascalOnMap (sub i) (hf i.val)) x hx m
  exact ai.comp k ki

private theorem pascalDenUnit (S : Alphabet) :
    IsUnit (den S (fun _ => 1) : RowRing S) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, I4Base.origin]
  exact isUnit_one

/-- The sparse Pascal series obtained by applying the inverse linear symbol to the seed z. -/
def sparsePascalSeries (T : PrimeAlphabet) : Series :=
  let u := (pascalDenUnit T.val).unit
  operateRow T.property.1 ((u⁻¹ : (RowRing T.val)ˣ) : RowRing T.val) PowerSeries.X

/-- Expose the inverse symbol defining the sparse Pascal series. -/
theorem sparsePascalSymbol (T : PrimeAlphabet) :
    ∃ B : RowRing T.val, (den T.val (fun _ => 1) : RowRing T.val) * B = 1 ∧
      sparsePascalSeries T = operateRow T.property.1 B PowerSeries.X := by
  let u := (pascalDenUnit T.val).unit
  refine ⟨↑u⁻¹, ?_, rfl⟩
  exact (congrArg (fun r : RowRing T.val => r * ↑u⁻¹)
    (pascalDenUnit T.val).unit_spec.symm).trans (Units.mul_inv u)

theorem sparsePascalSeries_spec (T : PrimeAlphabet) :
    PascalOn (S := T.val) univ (sparsePascalSeries T) := by
  have hs := T.property.1
  let f := sparsePascalSeries T
  have z : PowerSeries.constantCoeff f = 0 := operateRow_zeroCoeff hs _ _
  have equation : applyOp T.val (den T.val (fun _ => 1)) f = PowerSeries.X := by
    obtain ⟨B,inverse,definition⟩ := sparsePascalSymbol T
    rw [show f = _ from definition, operateRow_polynomial_mul, inverse]
    simpa only [MvPolynomial.coe_one] using (operateRow_polynomial hs 1 (f := PowerSeries.X) (by simp)).trans (opOne _)
  have weights (p : T.val) : applyOp T.val (MvPolynomial.C (-1 : K) * MvPolynomial.X p) f =
      -V p.val f := by
    have e := opPrimePower hs p 1 z
    rw [pow_one,pow_one] at e
    rw [opMul hs _ _ z, opC, e, neg_one_smul]
  let A : MvPolynomial T.val K →+ Series :=
    ⟨⟨fun P => applyOp T.val P f, opZero _⟩,fun P Q => opAdd P Q f⟩
  change A (den T.val (fun _ => 1)) = PowerSeries.X at equation
  rw [den,map_add,map_sum] at equation
  have evalOne : A 1 = f := opOne _
  have evalTerm (p : T.val) : A (MvPolynomial.C (-1:K)*MvPolynomial.X p) = -V p.val f :=
    weights p
  simp_rw [evalOne,evalTerm,sum_neg_distrib] at equation
  exact ⟨z,sub_eq_iff_eq_add.mp (by simpa [sub_eq_add_neg] using equation)⟩

theorem sparsePascalAllDerivatives (logs : AllPrimeLogs) (x : K) (hx : InDisc x) :
    AlgebraicIndependent K (fun i : PrimeAlphabet × ℕ =>
      iteratedDeriv i.2 (germ (sparsePascalSeries i.1)) (embed x)) :=
  sparsePascalFamily logs sparsePascalSeries sparsePascalSeries_spec x hx

def threePrimes : PrimeAlphabet :=
  ⟨{2,3,5},by
    constructor
    · norm_num [PrimeSet,Finset.mem_insert,Finset.mem_singleton]
    · simp⟩

/-- The example of a Pascal cube of side ten, with no derivative orders above zero. -/
theorem sparsePascalCubeRank (logs : LogInput threePrimes.val) (x : K) (hx : InDisc x) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      (ordinary (m := 1) (fun _ : threePrimes.val => 10)
        (sparsePascalSeries threePrimes) x))) = 271 := by
  have rank := (boxJetValuesOfLogs threePrimes.property.1 logs threePrimes.property.2
    (sparsePascalSeries_spec threePrimes) (fun _ => 10) 1 x hx).2
  have count : threePrimes.val.card = 3 := by decide
  rw [rank]
  norm_num [boxSize,Finset.prod_const,count]

end I4Dispersa
