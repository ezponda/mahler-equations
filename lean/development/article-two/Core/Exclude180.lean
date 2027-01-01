import Core.Gap180
import Core.Conv180
import Core.Short180
noncomputable section
namespace II180
open Finset Real II109 II112 II111 II105 PowerSeries
open scoped NumberField Classical
variable {E I V : Type} [Field E] [NumberField E] [NormedField V] [CompleteSpace V]
variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] V] [IsUltrametricDist V]
open MvPolynomial
variable (F : PowerSeries E) (Z : I → PowerSeries E)
include p in
theorem exclude (σ : E →+* V) (α : E) (G d : ℕ) (Q : MvPolynomial (Option I) E)
    (W : MvPolynomial I (𝓞 E)) (a : ℕ) (c ρ κ S H : ℝ)
    (hf : constantCoeff F = 1) (ha : 1 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ ρ) (hs : 0 ≤ S)
    (hz : ∀ i, Summable (fun n => ‖σ (coeff n (Z i)) * (σ α ^ G)^n‖))
    (hf' : Summable (fun n => ‖σ (coeff n F) * (σ α ^ G)^n‖))
    (tr : ∀ Y, factor F Z Y → ∀ T : ℕ, Tr T (a^⌈c*log (T+2:ℝ)⌉₊) ((T+2:ℝ)^c) Y)
    (hw : eval₂ (σ.comp (algebraMap (𝓞 E) E)) (fun i => II180.sumValue σ (σ α ^ G) (Z i)) W = 0)
    (div : MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^G) Q)
    (deg : ∀ m ∈ Q.support, wt m ≤ d)
    (short : ∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ exp (ρ*G))
    (size : (Q.support.card:ℝ) ≤ exp S)
    (contact : finiteOrderLE (germ Z Q) H)
    (hx : ‖σ α ^ G‖ = exp (-κ*G))
    (margin : 3*expense (Module.finrank ℚ E) S c a d H + log 2 <
      (κ-((Module.finrank ℚ E:ℝ)+1)*ρ)*G) : False := by
  choose! z he hbound using short
  obtain ⟨f,good,eq⟩ := expandAux F Z Q d deg z he
  obtain ⟨w,hwlog,hw0,before⟩ := first F hf d _ _ contact
  have v := II180.vanishes σ α G d Z F Q W hf' hz hw div
  rw [eq] at hw0 before v
  rw [add_comm] at hwlog
  exact finiteGap (p:=p) Q.support z (fun m => m none) f σ (σ α ^ G) w a ρ κ G S c H
    hr (by positivity) hc hs ha hbound size (fun T i hi j => tr _ (good i hi j) T)
    hw0 before hwlog margin hx v

open Filter
open Polynomial in
def majorV (p H : Polynomial ℝ) (e c : ℝ) (a : ℕ) :=
  3*(Polynomial.C e*(p*(Polynomial.C c*H+1)*Polynomial.C (log a) +
    (p+p*Polynomial.C c*H)) + p*Polynomial.C c*Polynomial.C (log a)) + Polynomial.C (log 2)

theorem sufficient {q : ℕ} (p H : Polynomial ℝ) {e c δ : ℝ} {a : ℕ}
    (he : 1 ≤ e) (hc : 0 ≤ c) (ha : 1 ≤ a) (hq : 2 ≤ q) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ p.eval (k:ℝ) → 0 ≤ H.eval (k:ℝ) →
      3*expense e (p.eval (k:ℝ)) c a d (H.eval (k:ℝ)) + log 2 < δ*(q^k:ℕ) := by
  have hqr : (1:ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  filter_upwards [(II113.little (majorV p H e c a) q hqr).def (half_pos hδ)] with k h
  intro d hd hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos (by linarith : (0:ℝ) < q) _)] at h
  have l := (le_abs_self _).trans h
  rw [Nat.cast_pow]
  refine lt_of_le_of_lt ?_ (l.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ)
    (pow_pos (by linarith) k)))
  simp [majorV,expense]
  have la := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
  have ep : 0 ≤ e-1 := by linarith
  have pp := (Nat.cast_nonneg (α:=ℝ) d).trans hd
  have en : 0 ≤ e := by linarith
  gcongr
end II180
