import ArticleOne.I4BaseJetsR4
import ArticleOne.I4R4Final

/-! Run 102: Corollary 2.7 when only the ι-coordinate occurs, at every point of the disc.
Same proofs as `eulerRankIdeal`, `ordinaryRankIdeal` and `ordinaryRankGenerators`
(Base/I4BaseJetsR4.lean), with the regime fixed to the impulse branch and A(3) taken
from `I4R4Final.third`, so that the marked branch does not enter the proof term. -/

noncomputable section
namespace I4Base.Operators.Run102
open ArticleI ArticleI.Manuscript MvPolynomial I4Base.Operators
open scoped Classical
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

theorem eulerJetsOfRealQ (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    (impulse : ∀ i j, j.val ≠ none → A i j = 0) (s : I → ℕ) {x : K} (hx : InDisc x) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (eulerGerm hs A s x))) =
      (classRank (transformedRows A s) : Cardinal) ∧
    RingHom.ker (aeval (eulerGerm hs A s x)).toRingHom =
      Ideal.span (valueGenerators (transformedRows A s) (eulerGerm hs A s x)) := by
  obtain ⟨_,y,vals,rank,ideal⟩ := eulerImpulse (I4R4Final.third mat) hs A reg s impulse hx
  have yEq : y = eulerGerm hs A s x := funext fun i => (vals i).tsum_eq.symm
  exact yEq ▸ ⟨rank,ideal⟩

open JetTransport in
theorem ordinaryJetsOfRealQ {J : Type} [Fintype J] (mat : I4ExternalInputs.MatveevRealQ)
    (hs : PrimeSet S) (A : J → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    (impulse : ∀ i j, j.val ≠ none → A i j = 0) (m : J → ℕ) {x : K} (hx : InDisc x) :
    let A' := fun u : Initial m => A u.1
    let B := transformedRows A' order
    let f := fun j => action hs (A j)
    let y := eulerValue (m := m) f x
    let z := ordinaryValue (m := m) f x
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range z)) = (classRank B : Cardinal) ∧
      ∃ e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K,
        RingHom.ker (aeval z).toRingHom = Ideal.span (e.symm '' valueGenerators B y) := by
  dsimp only
  have cv (j : J) (k : ℕ) : Converges (euler k (action hs (A j))) :=
    converges (eulerSolutions hs A reg (fun _ => k) j)
  obtain ⟨changeVars,eq,ide⟩ := jetIdeals m (fun j => action hs (A j)) cv x hx
  let A' := fun u : Initial m => A u.1
  have ⟨rank,ideal⟩ := eulerJetsOfRealQ mat hs A' (fun u j => reg u.1 j)
    (fun u j => impulse u.1 j) order hx
  have hy : eulerGerm hs A' order x = eulerValue (m := m) (fun j => action hs (A j)) x := rfl
  rw [hy] at rank ideal
  rw [eq]
  refine ⟨rank,changeVars,(ide.trans (congrArg (Ideal.comap changeVars.toAlgHom.toRingHom) ideal)).trans ?_⟩
  rw [← Ideal.map_span]
  exact (Ideal.map_comap_of_equiv changeVars.symm.toRingEquiv).symm

end I4Base.Operators.Run102
