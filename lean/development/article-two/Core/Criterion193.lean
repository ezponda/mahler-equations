import Core.Return191
import Core.Main117
noncomputable section
namespace II193
open II105 MvPolynomial Filter
open scoped NumberField

def Bounds {E : Type*} [Field E] [NumberField E] (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) : Prop :=
  ∃ C : PowerSeries E, PowerSeries.constantCoeff C = 1 ∧
    ∃ a : ℕ, 1 ≤ a ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ F, (F = C ∨ ∃ i, F = C * Z k i) →
        ∀ T : ℕ, (∀ σ : E →+* ℂ, TruncNorm σ F T ≤ (T+2 : ℝ)^c) ∧
          ∀ i ≤ T, IsIntegral ℤ ((a : E)^⌈c * Real.log (T+2)⌉₊ * PowerSeries.coeff i F)

theorem enough {E : Type} [Field E] [NumberField E] {t : ℕ → ℕ}
    {Z : (k : ℕ) → Fin (t k) → PowerSeries E} (h : Bounds t Z) : CoefficientInput t Z := by
  obtain ⟨C,hC,a,ha,c,hc,h⟩ := h
  refine ⟨C,hC,a,ha,c,hc,?_⟩
  filter_upwards [h] with k hk
  intro F hF
  refine ⟨?_,hk F hF⟩
  intro z hz σ
  let d := ⌈c⌉₊
  apply Summable.of_norm_bounded_eventually
    ((summable_norm_pow_mul_geometric_of_norm_lt_one d hz).mul_left ((3:ℝ)^d))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have B : ‖σ (PowerSeries.coeff n F)‖ ≤ (n+2:ℝ)^c :=
    (Finset.single_le_sum (f:=fun i => ‖σ (PowerSeries.coeff i F)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      ((hk F hF n).1 σ)
  simp only [norm_mul,norm_pow,Complex.norm_natCast,← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have D : c ≤ (d:ℝ) := Nat.le_ceil _
  refine (B.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) D)).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem prop41 {E : Type} [Field E] [NumberField E]
    (q : ℕ) (α : E) (σ : E →+* ℂ) (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) :
  2 ≤ q → 0 < ‖σ α‖ → ‖σ α‖ < 1 →
  (∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (t k : ℝ) ≤ p.eval (k:ℝ)) →
  (∀ᶠ k in atTop, ∀ i (z : ℂ), ‖z‖ < 1 →
    Summable (fun n : ℕ => σ (PowerSeries.coeff n (Z k i)) * z^n)) →
  ContactInput t Z → Bounds t Z →
  ∀ (u : ℕ) (C₁ : ℝ), 0 < u → 0 < C₁ →
    ¬ (∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (t k)) (𝓞 E),
      W ≠ 0 ∧ W.totalDegree = u ∧
      (∀ m, ∀ τ : E →+* ℂ, ‖τ (algebraMap (𝓞 E) E (W.coeff m))‖ ≤ Real.exp (Real.exp (C₁*k))) ∧
      eval₂ (σ.comp (algebraMap (𝓞 E) E)) (fun i => sumValue σ (σ α ^ q^k) (Z k i)) W = 0) := by
  intro hq ha hz ht hs hc hb
  exact II117.arithmetic q α σ t Z hq ha hz ht hs hc (enough hb)
end II193
