import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
noncomputable section
namespace I4Dispersa.Printed
open Real Finset
open MvPolynomial Filter
open scoped Classical
variable {J R K I : Type} [CommRing R] [Field K] [Fintype I]

def height (ι : R →+* K) (σ : I → K →+* ℂ) (P : MvPolynomial J R) :=
  log ((insert (1:ℝ) ((P.support ×ˢ (univ : Finset I)).image
    (fun z => ‖σ z.2 (ι (P.coeff z.1))‖))).sup' (insert_nonempty _ _) id)

theorem transfer (ι : R →+* K) (σ : I → K →+* ℂ) (P : MvPolynomial J R)
    (i : J →₀ ℕ) :
    ∃ x : R, ι x = (MvPolynomial.map ι P).coeff i ∧
      ∀ j, ‖σ j (ι x)‖ ≤ exp (height ι σ P) := by
  let s := insert (1:ℝ) ((P.support ×ˢ (univ : Finset I)).image
    (fun z => ‖σ z.2 (ι (P.coeff z.1))‖))
  have hs : s.Nonempty := insert_nonempty _ _
  have p : 0 < s.sup' hs id := zero_lt_one.trans_le
    (le_sup' id (mem_insert_self _ _))
  refine ⟨P.coeff i,by rw [coeff_map],fun j => ?_⟩
  change _ ≤ exp (log (s.sup' hs id))
  rw [exp_log p]
  by_cases h : i ∈ P.support
  · have e : ‖σ j (ι (P.coeff i))‖ ∈ s := mem_insert_of_mem
      (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨h,mem_univ j⟩,rfl⟩)
    exact le_sup' id e
  · rw [notMem_support_iff.mp h,map_zero,map_zero,norm_zero]
    exact p.le

theorem printed (ι : R →+* K) (inj : Function.Injective ι) (σ : I → K →+* ℂ)
    (value : MvPolynomial J K → ℂ) (C δ : ℝ)
    (bound : ∀ u : ℕ, ∀ᶠ h : ℝ in atTop, ∀ F : MvPolynomial J K, F ≠ 0 →
      F.totalDegree ≤ u → (∀ i ∈ F.support, ∃ x : R, ι x = F.coeff i ∧
        ∀ j, ‖σ j (ι x)‖ ≤ exp h) →
      exp (-(C*h*exp (C*(log h)^(1-δ)))) ≤ ‖value F‖) (u : ℕ) :
    ∃ h₀ : ℝ, ∀ P : MvPolynomial J R, P ≠ 0 → P.totalDegree ≤ u →
      let h := height ι σ P
      h₀ ≤ h → exp (-(C*h*exp (C*(log h)^(1-δ)))) ≤ ‖value (MvPolynomial.map ι P)‖ := by
  obtain ⟨h₀,b⟩ := eventually_atTop.1 (bound u)
  refine ⟨h₀,?_⟩
  intro P n d h l
  apply b h l
  · exact (map_ne_zero_iff _ (MvPolynomial.map_injective ι inj)).mpr n
  · apply le_trans _ d
    unfold totalDegree
    apply Finset.sup_le
    intro i hi
    apply Finset.le_sup (f:=fun a : J →₀ ℕ => a.sum fun _ e => e)
    by_contra hn
    exact (mem_support_iff.mp hi) (by rw [coeff_map,notMem_support_iff.mp hn,map_zero])
  · exact fun i _ => transfer ι σ P i
theorem nonzero_and_log {z : ℂ} {a : ℝ} (h : exp a ≤ ‖z‖) :
    z ≠ 0 ∧ a ≤ log ‖z‖ := by
  have pos := (exp_pos a).trans_le h
  exact ⟨norm_pos_iff.mp pos, (le_log_iff_exp_le pos).mpr h⟩

end I4Dispersa.Printed
