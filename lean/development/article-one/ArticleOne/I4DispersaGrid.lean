import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaMargin
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

abbrev Grid (K : Type) [Field K] [NumberField K] (R d : ℕ) := Mon R d → I4Contacto.IB K → ℤ

def lin (K : Type) [Field K] [NumberField K] (c : I4Contacto.IB K → ℤ) :=
  ∑ i, (c i:K)*integralBasis K i

theorem linInj : Function.Injective (lin K) := by
  intro x y e
  have g (a : I4Contacto.IB K → ℤ) (i : I4Contacto.IB K) :
      (integralBasis K).repr (lin K a) i = (a i:ℚ) := by
    unfold lin
    simp_rw [← zsmul_eq_mul]
    simp only [map_sum,map_zsmul,Module.Basis.repr_self,Finsupp.finsetSum_apply,
      Finsupp.smul_apply,Finsupp.single_apply]
    simp
  funext i
  have h := congrArg (fun z => (integralBasis K).repr z i) e
  simpa only [g,Int.cast_inj] using h

def poly (K : Type) [Field K] [NumberField K] {R d : ℕ} (a : Mon R d → K) :=
  ∑ i, monomial i.val (a i)

theorem atMon (a : Mon R d → K) (j : Mon R d) : (poly K a).coeff j.val = a j := by
  rw [poly,coeff_sum,sum_eq_single j]
  · simp
  · intro i _ ne
    rw [coeff_monomial,if_neg (fun h => ne (Subtype.ext h))]
  · simp

theorem polyDeg (a : Mon R d → K) : (poly K a).totalDegree ≤ d := by
  apply degreeSum
  intro i _
  exact (totalDegree_monomial_le _ _).trans i.property

theorem polyRec (P : MvPolynomial (Fin R) K) (b : P.totalDegree ≤ d) :
    poly K (fun j : Mon R d => P.coeff j.val) = P := by
  ext e
  by_cases h : e.degree ≤ d
  · exact atMon _ ⟨e,h⟩
  have z (Q : MvPolynomial (Fin R) K) (g : Q.totalDegree ≤ d) : Q.coeff e = 0 := by
    by_contra n
    exact h ((le_totalDegree (mem_support_iff.mpr n)).trans g)
  rw [z _ (polyDeg _),z P b]

def decode (a : Grid K R d) := poly K (fun j => lin K (a j))

theorem decodeInj : Function.Injective (decode (K:=K) (R:=R) (d:=d)) := by
  intro a b e
  funext j
  apply linInj (K:=K)
  simpa only [decode,atMon] using congrArg (fun Q : MvPolynomial (Fin R) K => Q.coeff j.val) e

def cube (I : Type) [Fintype I] (l b : ℤ) := Fintype.piFinset (fun _ : I => Icc l b)

theorem memCube {I : Type} [Fintype I] {l b : ℤ} {x : I → ℤ} :
    x ∈ cube I l b ↔ ∀ i, l ≤ x i ∧ x i ≤ b := by simp [cube]

theorem cardCube (I : Type) [Fintype I] (l b : ℤ) :
    (cube I l b).card = (b+1-l).toNat ^ Fintype.card I := by
  simp [cube,Fintype.card_piFinset,Int.card_Icc]

def lattice (K : Type) [Field K] [NumberField K] (R d : ℕ) (l b : ℤ) :=
  (Fintype.piFinset (fun _ : Mon R d => cube (I4Contacto.IB K) l b)).image decode

theorem cardLattice (K : Type) [Field K] [NumberField K] (R d : ℕ) (l b : ℤ) :
    (lattice K R d l b).card =
      (b+1-l).toNat ^ (Fintype.card (I4Contacto.IB K)*M R d) := by
  rw [lattice,card_image_of_injective _ decodeInj]
  simp [Fintype.card_piFinset,cardCube,cardMon,pow_mul]

theorem outputGrid (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R d : ℕ} (P : MvPolynomial (Fin R) K) (L : ℝ),
      P.totalDegree ≤ d → PolyHouse P L →
      P ∈ lattice K R d (-⌊C*exp L⌋) ⌊C*exp L⌋ := by
  obtain ⟨C,p,h⟩ := I4Contacto.coordinateHouse K
  refine ⟨C,p,?_⟩
  intro R d P L deg house
  have g (i : Mon R d) : ∃ c : I4Contacto.IB K → ℤ,
      (∀ j, |(c j:ℝ)| ≤ C*exp L) ∧ P.coeff i.val = lin K c := by
    obtain ⟨x,e,b⟩ := house i.val
    exact h (P.coeff i.val) (e ▸ x.property) _ (exp_pos L).le (by rw [← e]; exact b)
  choose c bd eq using g
  apply mem_image.mpr
  refine ⟨c,Fintype.mem_piFinset.mpr (fun i => memCube.mpr (fun j => ?_)),?_⟩
  · have a := abs_le.mp (bd i j)
    exact ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith [a.1])),Int.le_floor.mpr a.2⟩
  · unfold decode
    have e : (fun i => lin K (c i)) = fun i => P.coeff i.val := funext fun i => (eq i).symm
    rw [e,polyRec P deg]

end Boxes
end I4Dispersa
