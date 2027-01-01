import FunctionIndependence
import RayLaurentRationalField
import ReciprocalSubspaceEndpoint
import Mathlib.RingTheory.Localization.Integer

/-! The functional-rank conjunct of Theorem A over the rational function
field, deduced from independence at infinitely many reciprocal integers. -/

noncomputable section
namespace ArticleI.R1
open MvPolynomial
open scoped Polynomial
open ArticleI.Manuscript

abbrev RationalField := FractionRing K[X]
abbrev LaurentField := HahnSeries ℤ K
local instance : Algebra RationalField LaurentField :=
  rayLaurentRationalField.toAlgebra

private theorem base_coe (p : K[X]) :
    algebraMap RationalField LaurentField (algebraMap K[X] RationalField p) =
      HahnSeries.ofPowerSeries ℤ K (polyCoeff p) := by
  change rayLaurentRationalField (algebraMap K[X] RationalField p) = _
  rw [rayLaurentRationalField, IsFractionRing.lift_algebraMap, polyCoeff_coe]
  rfl

theorem independentOverRationalField {I : Type} {f : I → Series}
    (ind : Function.Injective (functionEval f)) :
    AlgebraicIndependent RationalField (fun i => HahnSeries.ofPowerSeries ℤ K (f i)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P van
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X]) P.support P.coeff
  let c (a : I →₀ ℕ) : K[X] := if ha : a ∈ P.support then (hd a ha).choose else 0
  let Q : MvPolynomial I K[X] := ∑ a ∈ P.support, monomial a (c a)
  have cleared : map (algebraMap K[X] RationalField) Q =
      C (algebraMap K[X] RationalField (d : K[X])) * P := by
    ext a
    simp only [Q, coeff_map, coeff_sum, coeff_monomial, coeff_C_mul]
    by_cases ha : a ∈ P.support
    · rw [Finset.sum_eq_single_of_mem a ha (fun b _ h => if_neg h), if_pos rfl]
      simpa only [c, dif_pos ha, Algebra.smul_def] using (hd a ha).choose_spec
    · rw [notMem_support_iff.mp ha, mul_zero, Finset.sum_eq_zero]
      · simp
      · intro b hb
        exact if_neg (fun eq : b = a => ha (eq ▸ hb))
  have evalCleared :
      aeval (fun i => HahnSeries.ofPowerSeries ℤ K (f i))
        (map (algebraMap K[X] RationalField) Q) =
      HahnSeries.ofPowerSeries ℤ K (functionEval f Q) := by
    let lhs : MvPolynomial I K[X] →+* LaurentField :=
      (aeval (fun i => HahnSeries.ofPowerSeries ℤ K (f i))).toRingHom.comp
        (map (algebraMap K[X] RationalField))
    let rhs := (HahnSeries.ofPowerSeries ℤ K).comp (functionEval f)
    have eq : lhs = rhs := by
      apply ringHom_ext
      · intro p
        simpa [lhs, rhs, functionEval] using base_coe p
      · intro i
        simp [lhs, rhs, functionEval]
    exact DFunLike.congr_fun eq Q
  rw [cleared, map_mul, van, mul_zero] at evalCleared
  have qzero : Q = 0 := ind (HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    (evalCleared.symm.trans (map_zero _).symm))
  rw [qzero, map_zero] at cleared
  exact (mul_eq_zero.mp cleared.symm).resolve_left
    (C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective K[X] RationalField)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp d.prop)))


def functionalDegree {I : Type} (f : I → Series) : Cardinal :=
  Algebra.trdeg RationalField
    (IntermediateField.adjoin RationalField
      (Set.range (fun i => HahnSeries.ofPowerSeries ℤ K (f i))))

theorem functionalDegree_eq {I : Type} [Fintype I] (f : I → Series)
    (ind : ∀ (J : Type) [Fintype J] (a : J → I),
      LinearIndependent K ((cl ∘ f) ∘ a) → Function.Injective (functionEval (f ∘ a))) :
    functionalDegree f = (classRank f : Cardinal) := by
  classical
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ f)
  let : Fintype J := Fintype.ofInjective a inj
  let e := HahnSeries.ofPowerSeries ℤ K
  let y : I → LaurentField := e ∘ f
  let F := IntermediateField.adjoin RationalField (Set.range (y ∘ a))
  have fields : IntermediateField.adjoin RationalField (Set.range y) = F := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      have mem : cl (f i) ∈ Submodule.span K (Set.range ((cl ∘ f) ∘ a)) := by
        rw [span]
        exact Submodule.subset_span ⟨i,rfl⟩
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
      let g := f i - ∑ j, c j • f (a j)
      have rat : g ∈ rational := by
        apply (Submodule.Quotient.mk_eq_zero rational).mp
        change cl g = 0
        simp only [g, map_sub, map_sum, map_smul]
        exact sub_eq_zero.mpr hc.symm
      obtain ⟨r,hr⟩ := rayLaurentRationalField_of_rational g rat
      have sum_mem : (∑ j, e (c j • f (a j))) ∈ F := by
        apply F.sum_mem
        intro j _
        rw [PowerSeries.smul_eq_C_mul, map_mul, ← Polynomial.coe_C, ← polyCoeff_coe, ← base_coe]
        exact F.mul_mem (F.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩)
      have identity : y i = algebraMap RationalField LaurentField r + ∑ j, e (c j • f (a j)) := by
        change e (f i) = rayLaurentRationalField r + _
        rw [hr]
        change e (f i) = e g + _
        simp [g, map_sum]
      rw [identity]
      exact F.add_mem (F.algebraMap_mem _) sum_mem
    · rintro _ ⟨j,rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨a j,rfl⟩
  have ai : AlgebraicIndependent RationalField (y ∘ a) := independentOverRationalField (ind J a li)
  change Algebra.trdeg RationalField (IntermediateField.adjoin RationalField (Set.range y)) = _
  rw [fields, show F = _ from rfl, independentDegree ai, classRank, ← span, finrank_span_eq_card li]

theorem functionalDegreeAtMostTwoPrimes {I : Type} [Fintype I] {S : Alphabet}
    (primes : PrimeSet S) (size : S.card ≤ 2) {f : I → Series}
    (sol : ∀ i, SolutionOn S (f i)) :
    functionalDegree f = (classRank f : Cardinal) :=
  functionalDegree_eq f fun _ _ a li => functionIndependentReciprocal
    (fun _ hb => smallAlphabet MixedBaseMahler.twoPrimes S primes size _ (reciprocalDisc hb))
    (fun j => sol (a j)) li

theorem functionalDegreeOfPublishedSubspace {I : Type} [Fintype I] {S : Alphabet}
    (arithmetic : PublishedEffectiveSubspaceTheorem) (primes : PrimeSet S) {f : I → Series}
    (sol : ∀ i, SolutionOn S (f i)) :
    functionalDegree f = (classRank f : Cardinal) :=
  functionalDegree_eq f fun _ _ a li => functionIndependentReciprocal
    (reciprocalOfPublishedSubspace arithmetic S primes) (fun j => sol (a j)) li


theorem prescribedRankAndIdeal {I : Type} [Fintype I] {S : Alphabet}
    (primes : PrimeSet S) (size : S.card ≤ 2) {α : K} (ha : InDisc α)
    (f : I → Series) (sol : ∀ i, SolutionOn S (f i)) :
    Specializes f α ∧ functionalDegree f = (classRank f : Cardinal) :=
  ⟨smallAlphabet MixedBaseMahler.twoPrimes S primes size α ha I f sol,
    functionalDegreeAtMostTwoPrimes primes size sol⟩

theorem reciprocalRankAndIdeal {I : Type} [Fintype I] {S : Alphabet}
    (arithmetic : PublishedEffectiveSubspaceTheorem) (primes : PrimeSet S)
    {b : ℕ} (hb : 2 ≤ b) (f : I → Series) (sol : ∀ i, SolutionOn S (f i)) :
    Specializes f (1 / (b : K)) ∧ functionalDegree f = (classRank f : Cardinal) :=
  ⟨reciprocalOfPublishedSubspace arithmetic S primes b hb I f sol,
    functionalDegreeOfPublishedSubspace arithmetic primes sol⟩

end ArticleI.R1
