import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseRank

noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript
open scoped Classical
variable {S : Alphabet} {f : Series} {I : Type} [Fintype I]

def NormalizedPure (T : Alphabet) (g : Series) :=
  PowerSeries.constantCoeff g = 0 ∧
  ∃ D N : MvPolynomial T K, D.coeff 0 ≠ 0 ∧
    applyOp T D g = applyOp T N PowerSeries.X

def PureSpecialization := ∀ (T : Alphabet), PrimeSet T → ∀ x, InDisc x →
  ∀ (J : Type) [Fintype J] (g : J → Series), (∀ j, NormalizedPure T (g j)) → Specializes g x

theorem purePolynomial (hs : PrimeSet S) (h : NormalizedPure S f) :
    PolynomialSolution S f := by
  obtain ⟨z,D,N,u,e⟩ := h
  let inc : Polynomial K →+ Series :=
    ⟨⟨fun P => (P : Series),by simp⟩,fun _ _ => Polynomial.coe_add _ _⟩
  refine ⟨hs,z,D,fun eq => u (by rw [eq]; simp),
    ∑ a ∈ N.support, Polynomial.C (N.coeff a) * Polynomial.X ^ index S a,?_⟩
  change applyOp S D f = inc _
  rw [e,applyOp,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [VX (indexPos hs a).ne',PowerSeries.smul_eq_C_mul]
  change _ = ((Polynomial.C (N.coeff a) * Polynomial.X ^ index S a : Polynomial K) : Series)
  rw [Polynomial.coe_mul,Polynomial.coe_C]

theorem pureIff : PureSpecialization ↔ A3 := by
  constructor
  · intro step T ht x hx J inst g h
    obtain ⟨U,_,hu,b⟩ := enlarge ht h
    exact ⟨step U hu x hx J g (fun j => ⟨(h j).2.1,cleared hu (b j).1 (b j).2⟩),
      functional ht (fun j => solution (h j))⟩
  · intro a T ht x hx J inst g h
    exact (a T ht x hx J g (fun j => purePolynomial ht (h j))).1

theorem ofPure [ExternalInput.Evertse] (step : PureSpecialization) : I4Base.TheoremA :=
  ⟨first,second,pureIff.mp step⟩

theorem unionPrime (S : I → Alphabet) (h : ∀ i, PrimeSet (S i)) :
    PrimeSet (Finset.univ.biUnion S) := by
  intro p hp
  obtain ⟨i,_,u⟩ := Finset.mem_biUnion.mp hp
  exact h i p u

theorem commonAlphabet (g : I → Series) (h : ∀ i, ∃ T, SolutionOn T (g i)) :
    ∃ S, PrimeSet S ∧ ∀ i, SolutionOn S (g i) := by
  choose T s using h
  let S := Finset.univ.biUnion T
  have ht : PrimeSet S := unionPrime T (fun i => (s i).1)
  refine ⟨S,ht,fun i => ?_⟩
  obtain ⟨hi,z,P,hp,a⟩ := s i
  have sub : T i ⊆ S := Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
  exact ⟨ht,z,_,widenNe sub hp,by rw [widenAction hi ht sub P z]; exact a⟩

theorem varyingReciprocal [ExternalInput.Evertse] {b : ℕ} (hb : 2 ≤ b) (g : I → Series)
    (h : ∀ i, ∃ T, SolutionOn T (g i)) : Conclusion g (1 / (b : K)) := by
  obtain ⟨S,hs,sol⟩ := commonAlphabet g h
  exact second S hs b hb I g sol

theorem varyingPolynomial (a : A3) {x : K} (hx : InDisc x) (g : I → Series)
    (h : ∀ i, ∃ T, PolynomialSolution T (g i)) : Conclusion g x := by
  choose T s using h
  have ht := unionPrime T (fun i => (s i).1)
  apply a _ ht x hx I g
  intro i
  obtain ⟨hi,z,P,hp,R,e⟩ := s i
  have sub := Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
  exact ⟨ht,z,_,widenNe sub hp,R,(widenAction hi ht sub P z).trans e⟩

end I4Base
