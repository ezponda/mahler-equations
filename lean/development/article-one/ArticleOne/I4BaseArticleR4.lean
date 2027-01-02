import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseAlgValues
import ArticleOne.I4BaseFaceA1
import ArticleOne.I4BaseMarkedA2
import ArticleOne.I4BaseCriterion
import ArticleOne.I4BaseDiscArticle
import ArticleOne.I4DispersaLogInput

noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript I4Dispersa
open scoped Classical

variable {S : Alphabet} {J : Type} [Fintype J]

omit [Fintype J] in
theorem impulseCut (hs : PrimeSet S) (B : J → RowRing S) (j : J) (n : ℕ) :
    PowerSeries.coeff n (operateRow hs (B j) PowerSeries.X) = I4Dispersa.cut B 0 n j := by
  by_cases hn : ∃ a : S →₀ ℕ, index S a = n
  · obtain ⟨a,rfl⟩ := hn
    rw [impulseOperator_read,cut_at hs _ a (I4Base.Reduction.nonnegWeight hs a)]
  have out : ¬∃ a : S →₀ ℕ, index S a = n ∧ 0 ≤ weight (primes S) a :=
    fun ⟨a,ha,_⟩ => hn ⟨a,ha⟩
  rw [cut,ite_eq_right out]
  by_cases zero : n = 0
  · rw [zero,PowerSeries.coeff_zero_eq_constantCoeff_apply,operateRow_zeroCoeff]
    rfl
  obtain ⟨a,y,hy,eq⟩ := factorIndex hs (Nat.pos_of_ne_zero zero)
  have ne : y ≠ 1 := fun h => hn ⟨a,by simpa [h] using eq.symm⟩
  have px : profile S y PowerSeries.X = 0 := by
    apply MvPowerSeries.ext
    intro b
    rw [profileCoeff,PowerSeries.coeff_X,MvPowerSeries.coeff_zero]
    have gt : 1 < y := lt_of_le_of_ne hy.1 ne.symm
    rw [ite_eq_right (by have := Nat.mul_le_mul_right y (indexPos hs b); omega)]
  rw [eq,← profileCoeff,operateRow_profile hs _ _ hy,px,mul_zero,MvPowerSeries.coeff_zero]
  rfl

omit [Fintype J] in
theorem impulseValue (hs : PrimeSet S) (B : J → RowRing S) (α : K) (y : J → ℂ)
    (v : Values (fun j => operateRow hs (B j) PowerSeries.X) α y) :
    I4Base.Reduction.xi B embed α (fun _ => 0) = y := by
  funext j
  rw [← (v j).tsum_eq, I4Base.Reduction.xi, map_zero,zero_add]
  simp_rw [ArticleI.term, impulseCut hs B]
  have atIdx (a : S →₀ ℕ) :
      I4Dispersa.cut B 0 (index S a) j = MvPowerSeries.coeff a (B j) :=
    congrFun (cut_at hs B a (I4Base.Reduction.nonnegWeight hs a)) j
  simp_rw [← atIdx]
  apply (indexInj hs).tsum_eq (f := fun n => embed (cut B 0 n j) * embed α ^ n)
  intro n hn
  by_contra absent
  have out : ¬∃ a : S →₀ ℕ, index S a = n ∧ 0 ≤ weight (primes S) a :=
    fun ⟨a,ha,_⟩ => absent ⟨a,ha⟩
  exact hn (by simp [I4Dispersa.cut,out])

/-- The gap estimate needed on the alphabet produced by the polynomial right-hand sides. -/
def AllPrimeLogs : Prop := ∀ S : Alphabet, PrimeSet S → LogInput S

theorem sparseOfLogs (logs : AllPrimeLogs) : SparseIndependence := by
  intro T ht x hx I inst B reg ind y v
  rcases isEmpty_or_nonempty I with empty | nonempty
  · exact algebraicIndependent_empty_type
  obtain ⟨D,N,one,h⟩ := commonBandDenominator T B reg
  have eq (i : I) : (D : RowRing T) * B i = (N i : RowRing T) := by
    simpa [apply_ite,ite_smul] using h (fun j => if i = j then 1 else 0)
  rw [← impulseValue ht B x y v]
  exact Descent.independent _ (Descent.algValues ht (logs T ht) D
    ((MvPolynomial.constantCoeff_eq D).symm.trans one) N B eq ind x hx (fun _ => 0))

theorem thirdOfLogs (logs : AllPrimeLogs) : A3 :=
  fun _ hs _ hx _ _ _ sol =>
    ⟨thirdSpecializes (sparseOfLogs logs) hs hx sol,
      PrintedFace.functionalDegree hs (fun i => solution (sol i))⟩

theorem theoremAOfLogs [ExternalInput.Evertse] (logs : AllPrimeLogs) : I4Base.TheoremA :=
  ⟨PrintedFace.first,PrintedMark.second,thirdOfLogs logs⟩

theorem theoremAOfMatveevQ [ExternalInput.Evertse] (mat : External.MatveevQ) : I4Base.TheoremA :=
  theoremAOfLogs (fun _ hs => logInput_fromMatveevQ mat hs)

theorem pureOfLogs (logs : AllPrimeLogs) : PureSpecialization :=
  fun S hs x hx I _ f sol => (thirdOfLogs logs S hs x hx I f (fun i => purePolynomial hs (sol i))).1

/-- The three alternatives of Theorem A (toc:rank), allowing each equation
its own alphabet in the reciprocal and polynomial cases. -/
def OpeningTheorem : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → Series) (α : K), InDisc α →
    (∀ i, ∃ S, SolutionOn S (f i)) →
    ((∃ S, PrimeSet S ∧ S.card ≤ 2 ∧ ∀ i, SolutionOn S (f i)) ∨
      (∃ b : ℕ, 2 ≤ b ∧ α = 1 / (b : K)) ∨
      (∀ i, ∃ S, PolynomialSolution S (f i))) → Conclusion f α

theorem openingOfLogs [ExternalInput.Evertse] (logs : AllPrimeLogs) : OpeningTheorem := by
  intro I inst f α hα sol casesA
  rcases casesA with ⟨S,hs,sz,h⟩ | ⟨b,hb,rfl⟩ | polynomial
  · exact PrintedFace.first S hs sz α hα I f h
  · exact PrintedMark.varyingReciprocal hb f sol
  · exact varyingPolynomial (thirdOfLogs logs) hα f polynomial

end I4Base

namespace I4Base
open ArticleI ArticleI.Manuscript I4Dispersa MvPolynomial
open scoped Polynomial

theorem Disc.Presentation.rationalRank {I J L : Type} [Fintype I] [Fintype J]
    [Field L] [Algebra K L] {f : I → Series} (B : Disc.Presentation embed rational f J)
    (ind : AlgebraicIndependent K[X] (f ∘ B.a)) :
    letI : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
    Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L)
      (Set.range (Functional.formalMap (K := K) (L := L) ∘ f))) = (classRank f : Cardinal) := by
  let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let F := Functional.Rat L
  let y := Functional.formalMap (K := K) (L := L) ∘ f
  let g := y ∘ B.a
  let G := IntermediateField.adjoin F (Set.range g)
  have indG : AlgebraicIndependent F g := CoeffExtension.extendRational (f ∘ B.a) ind
  have inside (i : I) : y i ∈ G := by
    have hc (p : Polynomial K) :
        Functional.formalMap (K := K) (L := L) (p : Series) =
          CoeffExtension.rationalLaurent (K := L) (Functional.polyMap (L := L) p) := by
      have hh := RingHom.congr_fun (Functional.mapsAgree (K := K) (L := L) embed)
        (algebraMap K[X] (Disc.Regular embed) p)
      simpa only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Disc.series_poly,
        Functional.regularMap,IsLocalization.lift_eq] using hh
    have cst (c : K) :
        Functional.formalMap (K := K) (L := L) (algebraMap K Series c) ∈ G := by
      have hh := hc (Polynomial.C c)
      rw [Polynomial.coe_C] at hh
      simp only [PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply,hh]
      exact G.algebraMap_mem _
    have hr : Functional.formalMap (K := K) (L := L) (Disc.series embed (B.r i)) ∈ G := by
      have eq := RingHom.congr_fun (Functional.mapsAgree (K := K) (L := L) embed) (B.r i)
      change Functional.formalMap (K := K) (L := L) (Disc.series embed (B.r i)) =
        CoeffExtension.rationalLaurent (K := L) (Functional.regularMap (L := L) embed (B.r i)) at eq
      rw [eq]
      exact G.algebraMap_mem _
    change Functional.formalMap (K := K) (L := L) (f i) ∈ G
    rw [B.formal i,map_add,map_sum]
    apply G.add_mem _ hr
    apply G.sum_mem
    intro j _
    rw [map_mul]
    exact G.mul_mem (cst _) (IntermediateField.subset_adjoin F (Set.range g) ⟨j,rfl⟩)
  have eq : IntermediateField.adjoin F (Set.range y) = G := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact inside i)
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨j,rfl⟩
      exact IntermediateField.subset_adjoin F (Set.range y) ⟨B.a j,rfl⟩
  change Algebra.trdeg F (IntermediateField.adjoin F (Set.range y)) = _
  rw [eq,show G = _ from rfl,independentDegree indG,classRank]
  change (Fintype.card J : Cardinal) = (Module.finrank K (Submodule.span K (Set.range (rational.mkQ ∘ f))) : Cardinal)
  rw [← B.span_eq,
    finrank_span_eq_card B.independent]

/-- Functional generators for a single presentation, with coefficients in every
extension of the rational function field obtained by extending the constants. -/
def FunctionalRelations {I : Type} [Fintype I] (f : I → Series) : Prop :=
  ∃ (J : Type) (fin : Fintype J)
    (B : @Disc.Presentation K _ embed rational I f J fin),
    (∀ c : I → K, (∑ i, c i • f i) ∈ rational ↔ ∀ j, ∑ i, c i * B.M i j = 0) ∧
    ∀ (L : Type) [Field L] [Algebra K L],
      letI : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
      letI : Algebra K (Functional.Rat L) := (Functional.constMap (K := K) (L := L)).toAlgebra
      Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L)
        (Set.range (Functional.formalMap (K := K) (L := L) ∘ f))) = (classRank f : Cardinal) ∧
      RingHom.ker (aeval (Functional.formalMap (K := K) (L := L) ∘ f)).toRingHom =
        Ideal.span (Functional.forms B.M ((Functional.regularMap embed : Disc.Regular embed →+*
          Functional.Rat L) ∘ B.r))

theorem functionalRelations {S : Alphabet} (hs : PrimeSet S) {I : Type} [Fintype I]
    (f : I → Series) (sol : ∀ i, SolutionOn S (f i)) : FunctionalRelations f := by
  obtain ⟨J,inst,⟨B⟩⟩ := Disc.articlePresentation f (fun i => converges (sol i))
  have p := PrintedFace.functionEval_injective hs (fun j => sol (B.a j)) B.independent
  have ai : AlgebraicIndependent K[X] (f ∘ B.a) :=
    (algebraicIndependent_iff_injective_aeval).mpr p
  refine ⟨J,inst,B,Functional.classKernel embed B,?_⟩
  intro L field alg
  exact ⟨B.rationalRank (L := L) ai, Functional.rationalIdeal (K := K) (L := L) embed B ai⟩

/-- The functional part of the rank theorem on normalized scalar solutions. -/
def FunctionalPart : Prop :=
  ∀ (S : Alphabet), PrimeSet S → ∀ (I : Type) [Fintype I] (f : I → Series),
    (∀ i, SolutionOn S (f i)) →
      R1.functionalDegree f = (classRank f : Cardinal) ∧ FunctionalRelations f

theorem functionalPart : FunctionalPart := by
  intro S hs I inst f sol
  exact ⟨PrintedFace.functionalDegree hs sol,functionalRelations hs f sol⟩

theorem articleOfLogs [ExternalInput.Evertse] (logs : AllPrimeLogs) : OpeningTheorem ∧ FunctionalPart :=
  ⟨openingOfLogs logs,functionalPart⟩

theorem articleOfMatveevQ [ExternalInput.Evertse] (mat : External.MatveevQ) : OpeningTheorem ∧ FunctionalPart :=
  articleOfLogs (fun _ hs => logInput_fromMatveevQ mat hs)

end I4Base
