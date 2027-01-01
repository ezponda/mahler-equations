import Core.Trunc109
noncomputable section
namespace II109
open Finset PowerSeries Real II105
open scoped Classical
variable {E I : Type} [Field E] [NumberField E] {d : ℕ}
def aux (s : Finset I) (z : I → ℤ) (m : I → ℕ) (f : I → Fin d → PowerSeries E) :=
  ∑ i ∈ s, C (z i : E) * (X ^ m i * ∏ j, f i j)
set_option maxHeartbeats 600000 in
theorem gap (s : Finset I) (z : I → ℤ) (m : I → ℕ) (f : I → Fin d → PowerSeries E)
    (σ : E →+* ℂ) (x : ℂ) (w : ℕ) (a : ℕ → ℕ) (ρ κ G A D S c : ℝ)
    (hρ : 0 ≤ ρ) (hG : 0 ≤ G) (hc : 0 ≤ c)
    (hz : ∀ i ∈ s, |(z i:ℝ)| ≤ exp (ρ*G)) (hs : (s.card:ℝ) ≤ exp S)
    (h : ∀ T : ℕ, ∀ i ∈ s, ∀ j, Tr T (a T) ((T+2:ℝ)^c) (f i j))
    (hw : coeff w (aux s z m f) ≠ 0) (before : ∀ i < w, coeff i (aux s z m f) = 0)
    (ha : 0 < a w) (hd : (a w:ℝ)^d ≤ exp D)
    (base : S+d*c*log (w+2:ℝ) ≤ A) (slope : d*c ≤ A)
    (loss : (Module.finrank ℚ E:ℝ)*D + (Module.finrank ℚ E - 1:ℝ)*(S+d*c*log (w+2:ℝ)) ≤ A)
    (margin : 3*A+log 2 < (κ-(Module.finrank ℚ E:ℝ)*ρ)*G)
    (hx : ‖x‖ = exp (-κ*G)) : sumValue σ x (aux s z m f) ≠ 0 := by
  have b (n : ℕ) (τ : E →+* ℂ) :
      ‖τ (coeff n (aux s z m f))‖ ≤ exp (ρ*G+(S+d*c*log (n+2:ℝ))) := by
    refine ((shortSum s z m f hz (h n) n le_rfl).2 τ).trans ?_
    rw [Real.rpow_def_of_pos (by positivity : 0 < (n+2:ℝ)),← exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ exp (ρ*G) *
      exp ((d:ℝ)*(log (n+2:ℝ)*c)))).trans_eq ?_
    rw [← exp_add,← exp_add]
    congr 1;ring
  have i := (shortSum s z m f hz (h w) w le_rfl).1
  have dc : 0 ≤ (d:ℝ)*c := by positivity
  refine nonzero σ _ x w hw before (a w ^ d) (pow_pos ha _) (by rw [Nat.cast_pow];exact i)
    ρ κ G A D _ hρ hG (dc.trans slope) margin hx (by rwa [Nat.cast_pow]) (b w) loss ?_
  intro n
  refine (b (n+1+w) σ).trans (exp_le_exp.mpr ?_)
  have l : log ((n+1+w:ℕ)+2:ℝ) ≤ log (w+2:ℝ)+log (n+2:ℝ) := by
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) w]
  have p := mul_le_mul_of_nonneg_left l dc
  have q := mul_le_mul_of_nonneg_right slope (log_nonneg (by
    linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n+2:ℝ)))
  linarith
