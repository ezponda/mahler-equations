import ArticleOne.I4DescensoSeriesCost
namespace I4Descenso
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type} {D X d B C e : ℕ}

def PolyCost (e C : ℕ) (P : MP I) := ∀ a, Cost e C (P.coeff a)
def sizeZ (P : MvPolynomial I ℤ) := P.support.sup (fun a => (P.coeff a).natAbs)
def heightZ (P : MvPolynomial I ℤ) := Real.log (max 2 (sizeZ P:ℝ))
def ratPoly (P : MvPolynomial I ℤ) := MvPolynomial.map (Int.castRingHom ℚ) P

theorem ratDegree (P : MvPolynomial I ℤ) : (ratPoly P).totalDegree = P.totalDegree := by
  unfold ratPoly totalDegree
  rw [MvPolynomial.support_map_of_injective P (show Function.Injective (Int.castRingHom ℚ)
      from fun _ _ eq => Int.cast_injective (α := ℚ) eq)]

theorem ratCost (P : MvPolynomial I ℤ) : PolyCost 1 (sizeZ P) (ratPoly P) := by
  intro a
  rw [ratPoly,coeff_map]
  apply Cost.int
  by_cases z : P.coeff a = 0
  · simp [z]
  exact le_sup (f := fun b => (P.coeff b).natAbs) (mem_support_iff.mpr z)

theorem clearPoly {P : MP I} (h : PolyCost e C P) (ep : 0 < e) :
    ∃ R : MvPolynomial I ℤ, ratPoly R = (e:ℚ) • P ∧ sizeZ R ≤ C ∧ R.totalDegree = P.totalDegree ∧
      (P ≠ 0 → R ≠ 0) := by
  choose z hz cap using h
  let R : MvPolynomial I ℤ := ∑ a ∈ P.support, monomial a (z a)
  have read (a) : R.coeff a = z a := by
    unfold R
    rw [coeff_sum]
    by_cases mem : a ∈ P.support
    · simp [coeff_monomial,mem]
    have zero : P.coeff a = 0 := notMem_support_iff.mp mem
    have eq := hz a
    simp [zero] at eq
    simp [coeff_monomial,mem,eq]
  have eq : ratPoly R = (e:ℚ) • P := by
    ext a
    rw [ratPoly,coeff_map,read,coeff_smul]
    exact hz a
  have supp : (ratPoly R).support = P.support := by
    rw [eq]
    ext a
    simp [mem_support_iff,ep.ne']
  refine ⟨R,eq,by unfold sizeZ; exact Finset.sup_le (fun a _ => by rw [read]; exact cap a),?_,?_⟩
  · rw [← ratDegree R,totalDegree,supp]; rfl
  · intro nz zero
    rw [zero,ratPoly,map_zero] at eq
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr ep.ne' : (e:ℚ) ≠ 0) nz) eq.symm

theorem wordCost (s : Slots D) (v : Fin D → I) : PolyCost 1 1 (word s v) := by
  intro a
  have eq := monomial_sum_prod s (fun j => Finsupp.single (v j) 1) (fun _ => (1:ℚ))
  rw [prod_const_one] at eq
  rw [word,show (∏ j ∈ s, X (v j) : MP I) = _ from eq.symm,coeff_monomial]
  split
  · exact ⟨1,by simp,by simp⟩
  exact .zero _ _

variable [Fintype I]

theorem cardSupport (P : MP I) (le : P.totalDegree ≤ D) :
    P.support.card ≤ (D+1)^Fintype.card I := by
  let encode : P.support → I → Fin (D+1) := fun a i =>
    ⟨a.val i,Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans ((le_totalDegree a.property).trans le))⟩
  have inj : Function.Injective encode := by
    intro a b eq
    exact Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun eq i)))
  simpa using Fintype.card_le_of_injective encode inj

end
end I4Descenso
