import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseJetTransport

noncomputable section
namespace I4Base.Operators
open ArticleI ArticleI.Manuscript MvPolynomial
open scoped Classical
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

def JetRegime (A : I → L → RowRing S) (x : K) : Prop :=
  (∃ e, printedMark x e) ∨ (A3 ∧ ∀ i j, j.val ≠ none → A i j = 0)

def eulerGerm (hs : PrimeSet S) (A : I → L → RowRing S) (s : I → ℕ) (x : K) (i : I) :=
  germ (euler (s i) (action hs (A i))) (embed x)

theorem eulerClassCondition (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ) (c : I → K) :
    (∑ i, c i • euler (s i) (action hs (A i))) ∈ rational ↔
      ∀ j, (∑ i, c i • transformedRows A s i j) ∈ polynomialRows S := by
  simp only [actionEuler hs A s]
  exact actionCriterion hs _ (transformedRows_regular A reg s) c

theorem eulerFunctions (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ) :
    ∃ b : I → Disc.Regular embed, ∀ (E : Type) [Field E] [Algebra K E],
      letI : Algebra (Functional.Rat E) (LaurentSeries E) := CoeffExtension.rationalLaurent.toAlgebra
      letI : Algebra K (Functional.Rat E) := (Functional.constMap (K := K) (L := E)).toAlgebra
      let v := fun i => Functional.formalMap (K := K) (L := E) (euler (s i) (action hs (A i)))
      Algebra.trdeg (Functional.Rat E) (IntermediateField.adjoin (Functional.Rat E) (Set.range v)) =
          (classRank (transformedRows A s) : Cardinal) ∧
        RingHom.ker (aeval v).toRingHom =
          Ideal.span (functionGenerators (transformedRows A s)
            (fun i => Functional.regularMap (L := E) embed (b i))) := by
  obtain ⟨b,h⟩ := functions hs (transformedRows A s) (transformedRows_regular A reg s)
  refine ⟨b,?_⟩
  intro E field alg
  have eq : (fun i => Functional.formalMap (K := K) (L := E) (euler (s i) (action hs (A i)))) =
      fun i => Functional.formalMap (K := K) (L := E) (action hs (transformedRows A s i)) := by
    funext i
    rw [actionEuler]
  dsimp only
  rw [eq]
  exact h E

theorem eulerRankIdeal [ExternalInput.Evertse] (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ) {x : K} (hx : InDisc x)
    (regime : JetRegime A x) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (eulerGerm hs A s x))) =
      (classRank (transformedRows A s) : Cardinal) ∧
    RingHom.ker (aeval (eulerGerm hs A s x)).toRingHom =
      Ideal.span (valueGenerators (transformedRows A s) (eulerGerm hs A s x)) := by
  have special : (∀ i, Converges (euler (s i) (action hs (A i)))) ∧ ∃ y : I → ℂ,
      Values (fun i => euler (s i) (action hs (A i))) x y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (classRank (transformedRows A s) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
        Ideal.span (valueGenerators (transformedRows A s) y) := by
    rcases regime with ⟨e,mark⟩ | ⟨a3,impulse⟩
    · exact eulerMarked hs A reg s mark
    · exact eulerImpulse a3 hs A reg s impulse hx
  obtain ⟨_,y,vals,rank,ideal⟩ := special
  have yEq : y = eulerGerm hs A s x := funext fun i => (vals i).tsum_eq.symm
  exact yEq ▸ ⟨rank,ideal⟩

open JetTransport in
theorem ordinaryRankIdeal [ExternalInput.Evertse] {J : Type} [Fintype J] (hs : PrimeSet S) (A : J → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (m : J → ℕ) {x : K} (hx : InDisc x)
    (regime : JetRegime A x) :
    let A' := fun u : Initial m => A u.1
    let B := transformedRows A' order
    let f := fun j => action hs (A j)
    let y := eulerValue (m := m) f x
    let z := ordinaryValue (m := m) f x
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range z)) = (classRank B : Cardinal) ∧
      ∃ e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K,
        RingHom.ker (aeval z).toRingHom =
          Ideal.comap e.toAlgHom.toRingHom (Ideal.span (valueGenerators B y)) := by
  dsimp only
  have cv (j : J) (k : ℕ) : Converges (euler k (action hs (A j))) :=
    converges (eulerSolutions hs A reg (fun _ => k) j)
  obtain ⟨changeVars,eq,ide⟩ := jetIdeals m (fun j => action hs (A j)) cv x hx
  let A' := fun u : Initial m => A u.1
  have rr : JetRegime A' x := by
    rcases regime with mark | ⟨a3,h⟩
    · exact Or.inl mark
    · exact Or.inr ⟨a3,fun u j => h u.1 j⟩
  have ⟨rank,ideal⟩ := eulerRankIdeal hs A' (fun u j => reg u.1 j) order hx rr
  have hy : eulerGerm hs A' order x = eulerValue (m := m) (fun j => action hs (A j)) x := rfl
  rw [hy] at rank ideal
  rw [eq]
  exact ⟨rank,changeVars,ide.trans (congrArg (Ideal.comap changeVars.toAlgHom.toRingHom) ideal)⟩

open JetTransport in
theorem ordinaryRankGenerators [ExternalInput.Evertse] {J : Type} [Fintype J] (hs : PrimeSet S) (A : J → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (m : J → ℕ) {x : K} (hx : InDisc x)
    (regime : JetRegime A x) :
    let A' := fun u : Initial m => A u.1
    let B := transformedRows A' order
    let f := fun j => action hs (A j)
    let y := eulerValue (m := m) f x
    let z := ordinaryValue (m := m) f x
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range z)) = (classRank B : Cardinal) ∧
      ∃ e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K,
        RingHom.ker (aeval z).toRingHom = Ideal.span (e.symm '' valueGenerators B y) := by
  dsimp only
  obtain ⟨rank,e,ideal⟩ := ordinaryRankIdeal hs A reg m hx regime
  refine ⟨rank,e,ideal.trans ?_⟩
  rw [← Ideal.map_span]
  exact (Ideal.map_comap_of_equiv e.symm.toRingEquiv).symm

theorem eulerLifting [ExternalInput.Evertse] (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (s : I → ℕ) :
    let f := fun i => euler (s i) (action hs (A i))
    ∃ (J : Type) (fin : Fintype J)
      (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ x (hx : InDisc x), JetRegime A x → B.LiftsAt x hx := by
  dsimp only
  obtain ⟨J,inst,B,lift⟩ := uniformLifting (fun i => euler (s i) (action hs (A i)))
    (fun i => converges (eulerSolutions hs A reg s i))
  refine ⟨J,inst,B,fun x hx regime => lift x hx ?_⟩
  rcases regime with ⟨e,mark⟩ | ⟨a3,impulse⟩
  · exact markedAtPoint x e mark S J _ (fun j => eulerSolutions hs A reg s (B.a j))
  · apply (a3 S hs x hx J _ _).1
    intro j
    change PolynomialSolution S (euler (s (B.a j)) (action hs (A (B.a j))))
    rw [actionEuler]
    exact impulsePolynomial hs _ (transformedRows_regular A reg s _) (transformedImpulse A s impulse _)

end I4Base.Operators
