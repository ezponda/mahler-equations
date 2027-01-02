import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseOmit
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {U C : Region S} {D : MvPolynomial S K} {f : Series}
variable {L : Labels} {A : L → MvPolynomial S K}

def Reduced (D : MvPolynomial S K) (A : L → MvPolynomial S K) :=
  ∀ R, R ∣ D → (∀ i, R ∣ A i) → IsUnit R

theorem cancelNumerators (d : D ≠ 0) (red : Reduced D A) (Q : MvPolynomial S K) :
    (∀ i, D ∣ Q * A i) ↔ D ∣ Q := by
  refine ⟨fun h => ?_,fun h i => dvd_mul_of_dvd_left h _⟩
  obtain ⟨R,W,G,c,b,e⟩ := UniqueFactorizationMonoid.exists_reduced_factors D d Q
  have g : G ≠ 0 := left_ne_zero_of_mul (b.symm ▸ d : G*R ≠ 0)
  have div (i : L) : R ∣ A i := by
    have a := h i
    rw [← b,← e,mul_assoc] at a
    exact c.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left g).mp a)
  have unit := red R ⟨G,by rw [mul_comm,b]⟩ div
  rw [← b,← e]
  exact mul_dvd_mul_left G unit.dvd

structure VectorData (S : Alphabet) (D : MvPolynomial S K)
    (A : L → MvPolynomial S K) (f : Series) : Prop where
  primes : PrimeSet S
  unit : constantCoeff D = 1
  zero : PowerSeries.constantCoeff f = 0
  equation : applyOp S D f = expression S L A
  reduced : Reduced D A

namespace VectorData
variable (v : VectorData S D A f)
include v

theorem nonzero : D ≠ 0 := fun h => by simpa [h] using v.unit

theorem sol (U : Region S) (a : U) : SolutionOn S (translates U f a) := by
  have s : SolutionOn S f := ⟨v.primes,v.zero,D,v.nonzero,by rw [v.equation]; exact expressionAllowed v.primes A⟩
  exact (familyIff v.primes _).mp (dilationFamily v.primes (indexPos v.primes a.val)
    ((familyIff v.primes _).mpr s))

theorem criterion (Q : MvPolynomial S K) :
    applyOp S Q f ∈ rational ↔ D ∣ Q := by
  have eq : applyOp S D (applyOp S Q f) = expression S L (fun i => Q * A i) := by
    rw [← opMul v.primes _ _ v.zero,mul_comm,opMul v.primes _ _ v.zero,v.equation,expressionAction v.primes]
  exact (scalarRational v.primes v.nonzero (opNormalized _ v.zero) eq).trans
    (cancelNumerators v.nonzero v.reduced Q)

theorem kernel (sat : Saturated C) :
    LinearMap.range (rowMap C D) =
      LinearMap.ker (Fintype.linearCombination K (cl ∘ translates C f)) := by
  ext c
  rw [rowRange sat v.unit,LinearMap.mem_ker,Fintype.linearCombination_apply,← v.criterion,
    encodedShift v.primes v.zero,← Submodule.Quotient.mk_eq_zero rational]
  change cl _ = 0 ↔ _
  rw [map_sum]
  simp only [map_smul,Function.comp_apply]

theorem rank (sat : Saturated C) :
    classRank (translates C f) = C.card - (Erode C D).card := by
  have r := (Fintype.linearCombination K (cl ∘ translates C f)).finrank_range_add_finrank_ker
  rw [← v.kernel sat,LinearMap.finrank_range_of_inj (rowInj sat v.unit),
    Fintype.range_linearCombination,Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,
    Fintype.card_coe] at r
  unfold classRank
  omega

theorem degree (sat : Saturated C) :
    R1.functionalDegree (translates C f) = ((C.card - (Erode C D).card : ℕ) : Cardinal) := by
  rw [functional v.primes (v.sol C),v.rank sat]

theorem dropColumns (sat : Saturated C) (sub : U ⊆ C) :
    R1.functionalDegree (translates U f) =
      ((U.card + Module.finrank K (LinearMap.range (omitted C U D)) - (Erode C D).card : ℕ) : Cardinal) := by
  have h := omitOfRange v.primes v.zero (v.kernel sat) (rowInj sat v.unit) sub
  rw [functional v.primes (v.sol U),← h,Nat.add_sub_cancel]

theorem pair (size : S.card ≤ 2) (U : Region S) {x : K} (hx : InDisc x) :
    Conclusion (translates U f) x := first S v.primes size x hx _ _ (v.sol U)

theorem reciprocal [ExternalInput.Evertse] (U : Region S) {b : ℕ} (hb : 2 ≤ b) :
    Conclusion (translates U f) (1/(b:K)) := second S v.primes b hb _ _ (v.sol U)
end VectorData
end I4Base

namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {U C : Region S} {D P : MvPolynomial S K} {f : Series}

theorem scalarVector (hs : PrimeSet S) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = applyOp S P PowerSeries.X) (red : IsRelPrime D P) :
    VectorData (L := {none}) S D (fun _ => P) f := by
  let L : Labels := {none}
  let j : L := ⟨none,by simp [L]⟩
  refine ⟨hs,u,z,?_,fun R hd h => red hd (h j)⟩
  rw [e,expression,Finset.sum_eq_single j]
  · change _ = applyOp S P (basisSeed none)
    rw [basisSeed,seedSequence,impulseSeed]
  · intro k _ h
    exact (h (Subtype.ext (Finset.mem_singleton.mp k.property))).elim
  · exact fun h => (h (mem_univ j)).elim

theorem scalarSpecializes (a3 : A3) (hs : PrimeSet S) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = applyOp S P PowerSeries.X)
    (U : Region S) {x : K} (hx : InDisc x) : Conclusion (translates U f) x := by
  apply a3 S hs x hx
  intro i
  let M := monomial i.val (1:K)
  have h : translates U f i = applyOp S M f := (opMonomial _ _).symm
  rw [h]
  apply purePolynomial hs
  exact ⟨opNormalized _ z,D,M*P,by rw [← constantCoeff_eq,u]; exact one_ne_zero,
    by rw [← opMul hs _ _ z,mul_comm,opMul hs _ _ z,e,opMul hs M P (by simp)]⟩
end I4Base
