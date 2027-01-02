import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseFaceFunctional
import ArticleOne.I4BaseMarkedPoint
import ArticleOne.I4Base
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

def Conclusion (g : I → Series) (x : K) :=
  Specializes g x ∧ R1.functionalDegree g = (classRank g : Cardinal)

def A1 := ∀ (T : Alphabet), PrimeSet T → T.card ≤ 2 → ∀ x, InDisc x →
  ∀ (J : Type) [Fintype J] (g : J → Series), (∀ j, SolutionOn T (g j)) → Conclusion g x

def A2 := ∀ (T : Alphabet), PrimeSet T → ∀ b : ℕ, 2 ≤ b →
  ∀ (J : Type) [Fintype J] (g : J → Series), (∀ j, SolutionOn T (g j)) → Conclusion g (1 / (b : K))

def A3 := ∀ (T : Alphabet), PrimeSet T → ∀ x, InDisc x →
  ∀ (J : Type) [Fintype J] (g : J → Series), (∀ j, PolynomialSolution T (g j)) → Conclusion g x

def TheoremA := A1 ∧ A2 ∧ A3

theorem first : A1 := fun _ h n _ a _ _ g s => R1.prescribedRankAndIdeal h n a g s
/-- Theorem A(2) at the reciprocals of the integers `b ≥ 2`. -/
theorem second [ExternalInput.Evertse] : A2 := fun S hs _ hb _ _ _ sol =>
  ⟨PrintedMark.specializesReciprocal hb (fun i => ⟨S,sol i⟩),PrintedFace.functionalDegree hs sol⟩

/-- The functional rank. No input is used. -/
theorem functional (hs : PrimeSet S) (h : ∀ i, SolutionOn S (f i)) :
    R1.functionalDegree f = (classRank f : Cardinal) :=
  PrintedFace.functionalDegree hs h

def IndependentSymbols (B : I → RowRing S) :=
  ∀ c : I → K, ∀ P : MvPolynomial S K, ∑ i, c i • B i = (P : RowRing S) → ∀ i, c i = 0

def SparseIndependence := ∀ (T : Alphabet) (ht : PrimeSet T) (x : K), InDisc x →
  ∀ (J : Type) [Fintype J] (B : J → RowRing T), (∀ j, RegularOperator T (B j)) →
    IndependentSymbols B → ∀ y, Values (fun j => operateRow ht (B j) PowerSeries.X) x y →
      AlgebraicIndependent K y

theorem symbols (hs : PrimeSet S) {B : I → RowRing S}
    (e : ∀ i, f i = operateRow hs (B i) PowerSeries.X)
    (li : LinearIndependent K (cl ∘ f)) : IndependentSymbols B := by
  intro c P eq
  let L := cl.comp (operatorSeries hs PowerSeries.X)
  have z : L (P : RowRing S) = 0 := by
    change cl (operateRow hs (P : RowRing S) PowerSeries.X) = 0
    rw [operateRow_polynomial hs P (by simp)]
    have hx : AllowedRHS PowerSeries.X :=
      ⟨by simp,Polynomial.X,1,⟨by simp,by simp⟩,by simp [Cyclotomic]⟩
    obtain ⟨_,N,D,r,_⟩ := allowedOp hs P hx
    exact (Submodule.Quotient.mk_eq_zero rational).mpr ⟨N,D,r⟩
  rw [← eq,map_sum] at z
  apply Fintype.linearIndependent_iff.mp li c
  simpa only [Function.comp_apply,e,map_smul,L,LinearMap.comp_apply,operatorSeries,
    LinearMap.coe_mk,AddHom.coe_mk] using z

theorem thirdSpecializes (arith : SparseIndependence) {T : Alphabet} (ht : PrimeSet T)
    {x : K} (hx : InDisc x) {g : I → Series} (h : ∀ i, PolynomialSolution T (g i)) :
    Specializes g x := by
  have sol := fun i => solution (h i)
  have conv := fun i => converges (sol i)
  let y := fun i => ∑' n, term (g i) (embed x) n
  have v : Values g x y := fun i => (conv i _ hx.2).of_norm.hasSum
  refine ⟨conv,y,v,?_⟩
  obtain ⟨U,_,hu,b⟩ := enlarge ht h
  obtain ⟨M,a,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ g)
  let : Fintype M := Fintype.ofInjective a inj
  have ai : AlgebraicIndependent K (y ∘ a) := by
    apply arith U hu x hx M (fun j => profile U 1 (g (a j))) (fun j => (b _).1)
      (symbols (f := g ∘ a) hu (fun j => (b _).2) li)
    intro j
    dsimp only [Function.comp_apply]
    rw [← (b (a j)).2]
    exact v _
  constructor
  · rw [fieldReduction v a span,independentDegree ai,classRank,← span,finrank_span_eq_card li]
  · exact kernelViaSublist _ y a ai (killsGenerators v) (basisReduction v a span)

theorem third (arith : SparseIndependence) : A3 :=
  fun _ ht _ hx _ _ _ h => ⟨thirdSpecializes arith ht hx h,functional ht (fun i => solution (h i))⟩

theorem ofSparseIndependence [ExternalInput.Evertse] (arith : SparseIndependence) : I4Base.TheoremA :=
  ⟨first,second,third arith⟩

end I4Base
