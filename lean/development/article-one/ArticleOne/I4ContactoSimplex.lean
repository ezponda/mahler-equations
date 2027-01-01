import ArticleOne.I4ContactoCellDegree
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} [Fintype I]
def dropSlack (b : Option I →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => b (some i))
def simplex (I : Type) [Fintype I] (d : ℕ) :=
  ((univ : Finset (Option I)).finsuppAntidiag d).image dropSlack

theorem simplexMem (b : I →₀ ℕ) (d : ℕ) : b ∈ simplex I d ↔ b.degree ≤ d := by
  constructor
  · intro h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    have e := (mem_finsuppAntidiag.mp m).1
    rw [Fintype.sum_option] at e
    rw [Finsupp.degree_eq_sum]
    change ∑ i, a (some i) ≤ d
    omega
  intro h
  let a : Option I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => Option.elim i (d-b.degree) b)
  refine mem_image.mpr ⟨a,mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩,Finsupp.ext (fun i => rfl)⟩
  rw [Fintype.sum_option]
  change d-b.degree + ∑ i, b i = d
  rw [← Finsupp.degree_eq_sum,Nat.sub_add_cancel h]

theorem simplexCard (I : Type) [Fintype I] (d : ℕ) :
    (simplex I d).card = (Fintype.card I+d).choose d := by
  unfold simplex
  rw [card_image_of_injOn,card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_option,
    show Fintype.card I+1+d-1=Fintype.card I+d by omega]
  intro a ha b hb eq
  have x := (mem_finsuppAntidiag.mp ha).1
  have y := (mem_finsuppAntidiag.mp hb).1
  rw [Fintype.sum_option] at x y
  have t (i : I) : a (some i) = b (some i) := DFunLike.congr_fun eq i
  simp_rw [t] at x
  ext i
  cases i with
  | none => omega
  | some i => exact t i

theorem simplexContains (P : MvPolynomial I K) {d : ℕ} (h : P.totalDegree ≤ d) :
    P.support ⊆ simplex I d :=
  fun i hi => (simplexMem i d).mpr ((le_totalDegree hi).trans h)

def allCells (I : Type) [Fintype I] (d H : ℕ) (E : List ℤ)
    (ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (nd : E.Nodup) :
    Cells I E (E.length * (Fintype.card I+d).choose d) d := by
  let T := Fin E.length × ↥(simplex I d)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card T =
    E.length * (Fintype.card I+d).choose d by simp [T,simplexCard])).symm
  refine ⟨fun i => (e i).2.val,fun i => centre E (e i).1,fun i =>
    (simplexMem _ _).mp (e i).2.property,fun i => ?_,?_⟩
  · rw [centreExact ran]
    exact E.get_mem _
  intro i j h
  apply e.injective
  apply Prod.ext
  · apply nd.get_inj_iff.mp
    rw [← centreExact ran,← centreExact ran,show centre E (e i).1 = centre E (e j).1 from congrArg Prod.snd h]
  exact Subtype.ext (congrArg Prod.fst h)
