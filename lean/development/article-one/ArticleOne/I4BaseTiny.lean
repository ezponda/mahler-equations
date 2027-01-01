import ArticleOne.I4BaseSmallPrime
noncomputable section
namespace I4Base.Reduction
open Filter Real I4Dispersa

def Tiny (m : ℕ → ℕ) (f : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop, f H ≤ (m H : ℝ)^ε
variable {m : ℕ → ℕ} {f g : ℕ → ℝ}

theorem tinyConst (grow : Tendsto m atTop atTop) (c : ℝ) : Tiny m (fun _ => c) := by
  intro ε e
  exact ((tendsto_rpow_atTop e).comp (tendsto_natCast_atTop_atTop.comp grow)).eventually
    (eventually_ge_atTop c)

theorem Tiny.add (x : Tiny m f) (y : Tiny m g) (grow : Tendsto m atTop atTop) :
    Tiny m (fun H => f H + g H) := by
  intro ε e
  filter_upwards [x _ (half_pos e),y _ (half_pos e),tinyConst grow 2 _ (half_pos e),
    grow.eventually (eventually_ge_atTop 1)] with H a b c l
  conv_rhs => rw [← add_halves ε,Real.rpow_add (show (0:ℝ) < m H by exact_mod_cast l)]
  nlinarith

theorem Tiny.mul (x : Tiny m f) (y : Tiny m g) (grow : Tendsto m atTop atTop)
    (gy : ∀ H, 0 ≤ g H) : Tiny m (fun H => f H * g H) := by
  intro ε e
  filter_upwards [x _ (half_pos e),y _ (half_pos e),
    grow.eventually (eventually_ge_atTop 1)] with H a b l
  conv_rhs => rw [← add_halves ε,Real.rpow_add (show (0:ℝ) < m H by exact_mod_cast l)]
  exact mul_le_mul a b (gy H) (by positivity)
end I4Base.Reduction
