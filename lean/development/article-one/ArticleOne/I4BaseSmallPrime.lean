import ArticleOne.I4BaseAvoid
noncomputable section
namespace I4Base.Reduction
open ArticleI Moduli I4Dispersa Filter Finset Real
open scoped Classical

variable {m E d : ℕ → ℕ}
theorem smallPrime (grow : Tendsto m atTop atTop) (dp : Subpower m d)
    (ep : LogSmall m E) (pos : ∀ᶠ H in atTop, 0 < E H) :
    Subpower m (fun H => pick (d H) (E H)) ∧
    ∀ᶠ H in atTop, valid (d H) (E H) (pick (d H) (E H)) := by
  have aux (ε : ℝ) (he : 0 < ε) : ∀ᶠ H in atTop,
      valid (d H) (E H) (pick (d H) (E H)) ∧ (pick (d H) (E H):ℝ) ≤ (m H:ℝ)^ε := by
    have gr : Tendsto (fun H => (m H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
    let x := fun H => (m H:ℝ)^(ε/2)
    have gx : Tendsto x atTop atTop := (tendsto_rpow_atTop (half_pos he)).comp gr
    have gl := tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop he).comp gr)
    have c : 0 < log 2/2 := by positivity
    filter_upwards [gl.eventually (baseLarge ∅),dp _ (half_pos he),ep _ (half_pos he),pos,
      gx.eventually (eventually_gt_atTop ((1+log 4)/ (log 2/2)+1)),
      gx.eventually (eventually_gt_atTop 1),grow.eventually (eventually_ge_atTop 1)] with H l a b e r s v
    let n := ⌊(m H:ℝ)^ε⌋₊
    change log 2/2 * n ≤ log (base ∅ n) at l
    have t : x H*x H < (n:ℝ)+1 := by
      unfold x
      rw [← Real.rpow_add (show (0:ℝ) < m H by exact_mod_cast v),add_halves]
      exact Nat.lt_floor_add_one _
    have w : (1+log 4)/(log 2/2) * x H < n := by
      nlinarith only [t,mul_lt_mul_of_pos_right r (zero_lt_one.trans s),s]
    rw [div_mul_eq_mul_div,div_lt_iff₀ c] at w
    have k : log (E H) + log 4*d H < log (base ∅ n) := by
      have u : log 4*d H ≤ log 4*x H := mul_le_mul_of_nonneg_left a (by positivity)
      change log (E H) ≤ x H at b
      linarith only [u,b,l,w]
    obtain ⟨good,le⟩ := least e k
    exact ⟨good,(Nat.cast_le.mpr le).trans (Nat.floor_le (by positivity))⟩
  exact ⟨fun ε h => (aux ε h).mono (fun _ a => a.2),(aux 1 one_pos).mono (fun _ a => a.1)⟩
end I4Base.Reduction
