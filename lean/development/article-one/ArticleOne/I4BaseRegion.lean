import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseConvex
import ArticleOne.I4BaseDispersa
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {C : Region S} {D : MvPolynomial S K} {f : Series}

def translates (C : Region S) (f : Series) (a : C) := V (index S a.val) f

theorem encodedShift (hs : PrimeSet S) (z : PowerSeries.constantCoeff f = 0)
    (v : C → K) : applyOp S (encodeRegion C v) f = ∑ a, v a • translates C f a := by
  let L : MvPolynomial S K →+ Series := ⟨⟨fun Q => applyOp S Q f,opZero _⟩,fun _ _ => opAdd _ _ _⟩
  change L (∑ a : C, monomial a.val (v a)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have m : monomial a.val (v a) = MvPolynomial.C (v a) * monomial a.val (1:K) := by
    rw [← MvPolynomial.smul_eq_C_mul,← map_smul,smul_eq_mul,mul_one]
  change applyOp S _ f = _
  rw [m,opMul hs _ _ z,opC,opMonomial]
  rfl

theorem regionKernel (hs : PrimeSet S) (sat : Saturated C) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X) :
    LinearMap.range (rowMap C D) =
      LinearMap.ker (Fintype.linearCombination K (cl ∘ translates C f)) := by
  ext v
  rw [rowRange sat u,LinearMap.mem_ker,Fintype.linearCombination_apply]
  have eq : ∑ i, v i • (cl ∘ translates C f) i = cl (applyOp S (encodeRegion C v) f) := by
    rw [encodedShift hs z,map_sum]
    simp only [map_smul,Function.comp_apply]
  rw [eq]
  let L : Labels := {none}
  let j : L := ⟨none,by simp [L]⟩
  have a : applyOp S D (applyOp S (encodeRegion C v) f) =
      expression S L (fun _ => encodeRegion C v) := by
    rw [← opMul hs _ _ z,mul_comm,opMul hs _ _ z,e,expression,Finset.sum_eq_single j]
    · change _ = applyOp S _ (basisSeed none)
      rw [basisSeed,seedSequence,impulseSeed]
    · intro k _ h
      exact (h (Subtype.ext (Finset.mem_singleton.mp k.property))).elim
    · exact fun h => (h (mem_univ j)).elim
  have nz : D ≠ 0 := fun h => by simp [h] at u
  have crit := scalarRational hs nz (opNormalized _ z) a
  exact ⟨fun h => (Submodule.Quotient.mk_eq_zero rational).mpr (crit.mpr (fun _ => h)),
    fun h => crit.mp ((Submodule.Quotient.mk_eq_zero rational).mp h) j⟩

theorem regionRank (hs : PrimeSet S) (sat : Saturated C) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X) :
    classRank (translates C f) = C.card - (Erode C D).card := by
  have rank := (Fintype.linearCombination K (cl ∘ translates C f)).finrank_range_add_finrank_ker
  rw [← regionKernel hs sat u z e,LinearMap.finrank_range_of_inj (rowInj sat u),
    Fintype.range_linearCombination,Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,
    Fintype.card_coe] at rank
  unfold classRank
  omega

theorem regionValues [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S) (sat : Saturated C)
    (u : constantCoeff D = 1) (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = PowerSeries.X) (x : K) (hx : InDisc x) :
    Conclusion (translates C f) x ∧ classRank (translates C f) = C.card - (Erode C D).card := by
  refine ⟨(ofDispersa arith).2.2 S hs x hx _ _ ?_,regionRank hs sat u z e⟩
  intro a
  let M := monomial a.val (1:K)
  have h : translates C f a = applyOp S M f := (opMonomial _ _).symm
  rw [h]
  apply purePolynomial hs
  exact ⟨opNormalized _ z,D,M,by rw [← constantCoeff_eq,u]; exact one_ne_zero,
    by rw [← opMul hs _ _ z,mul_comm,opMul hs _ _ z,e]⟩
end I4Base
