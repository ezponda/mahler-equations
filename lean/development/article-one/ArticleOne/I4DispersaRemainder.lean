import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaPick
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI I4Base.Moduli MvPowerSeries
open scoped Classical
variable {S : Alphabet} {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] {m b : ℕ}

theorem polySum (P : κ → MvPolynomial S F) (c : κ → F) :
    ((∑ j, c j • P j : MvPolynomial S F) : MvPowerSeries S F) =
      ∑ j, c j • (P j : MvPowerSeries S F) := by
  let f : MvPolynomial S F →+ MvPowerSeries S F :=
    ⟨⟨fun Q => Q,MvPolynomial.coe_zero⟩,fun _ _ => MvPolynomial.coe_add _ _⟩
  change f _ = _
  rw [map_sum]
  exact sum_congr rfl fun j _ => MvPolynomial.coe_smul _ _

theorem polyBound (P : κ → MvPolynomial S F) (c : κ → F) (h : ∀ j, (P j).totalDegree ≤ b) :
    (∑ j, c j • P j).totalDegree ≤ b := by
  suffices ∀ t : Finset κ, (∑ j ∈ t, c j • P j).totalDegree ≤ b from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [sum_insert hj]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_smul_le _ _).trans (h j)) ih)

theorem remainder (D : MvPolynomial S F) (hd : D ≠ 0) (db : D.totalDegree ≤ b)
    (B : MvPowerSeries S F) (C : κ → MvPowerSeries S F) (c : κ → F)
    (bn : ∃ A : MvPolynomial S F, A.totalDegree ≤ b ∧ (D : MvPowerSeries S F)*B = A)
    (cn : ∀ j, ∃ P : MvPolynomial S F, P.totalDegree ≤ b ∧ (D : MvPowerSeries S F)*C j = P)
    (h : ∑ j, c j • testcol b (C j) = testcol b B) :
    ∃ G : MvPolynomial S F, G.totalDegree ≤ b ∧
      B = ∑ j, c j • C j + (G : MvPowerSeries S F) := by
  obtain ⟨A,ha,ea⟩ := bn
  choose P hp ep using cn
  let Q := ∑ j, c j • P j
  have deg : (A-Q).totalDegree ≤ b :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le ha (polyBound P c hp))
  have eq : (D : MvPowerSeries S F)*(B - ∑ j, c j • C j) = (A-Q : MvPolynomial S F) := by
    have diff : ((A-Q : MvPolynomial S F) : MvPowerSeries S F) = A - (Q : MvPowerSeries S F) := by
      apply eq_sub_iff_add_eq.mpr
      rw [← MvPolynomial.coe_add,sub_add_cancel]
    rw [mul_sub,ea,mul_sum,diff,show (Q : MvPowerSeries S F) = _ from polySum P c]
    simp_rw [mul_smul_comm,ep]
  obtain ⟨G,hg⟩ := (rows D _ _ hd eq db deg).mpr (by
    intro a lo hi
    have e := congrFun h (⟨a,(memBand a).mpr ⟨lo,hi⟩⟩ : band S b)
    rw [map_sub,map_sum,sub_eq_zero]
    simpa [testcol,Finset.sum_apply] using e.symm)
  refine ⟨G,?_,by rw [← hg]; abel⟩
  by_cases z : G = 0
  · simp [z]
  rw [hg,← MvPolynomial.coe_mul,MvPolynomial.coe_inj] at eq
  rw [← eq,MvPolynomial.totalDegree_mul_of_isDomain hd z] at deg
  omega
def IndependentClasses (B : ι → MvPowerSeries S F) :=
  ∀ c : ι → F, ∀ P : MvPolynomial S F, (∑ i, c i • B i) = P → ∀ i, c i = 0

theorem rowIndependent {B : ι → MvPowerSeries S F} (ind : IndependentClasses B)
    (J : ι → κ → F) (C : κ → MvPowerSeries S F) (P : ι → MvPolynomial S F)
    (eq : ∀ i, B i = ∑ j, J i j • C j + (P i : MvPowerSeries S F)) :
    LinearIndependent F J := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply ind c (∑ i, c i • P i)
  rw [polySum]
  simp_rw [eq,smul_add,Finset.smul_sum,smul_smul]
  rw [sum_add_distrib,sum_comm]
  have z (j : κ) : ∑ i, (c i * J i j) • C j = 0 := by
    have e := congrFun hc j
    simp [Finset.sum_apply] at e
    rw [← Finset.sum_smul,e,zero_smul]
  rw [sum_eq_zero (fun j _ => z j),zero_add]
end I4Dispersa
