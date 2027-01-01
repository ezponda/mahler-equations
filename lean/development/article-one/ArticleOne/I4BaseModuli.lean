import ArticleOne.I4BaseSaving
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset Filter Real
open scoped Classical

variable {S : Alphabet} {p : ℕ}

def ratio (m : ℕ) := log (period m) / log m

theorem ratio_le {m : ℕ} (hm : (1:ℝ) < m) (ε : ℝ) :
    ratio m ≤ ε ↔ (period m:ℝ) ≤ (m:ℝ)^ε := by
  have pos := zero_lt_one.trans hm
  have mp : 0 < m := by exact_mod_cast pos
  have pp : (0:ℝ) < period m := by exact_mod_cast periodPos mp
  rw [ratio,div_le_iff₀ (log_pos hm),← Real.log_le_log_iff pp (Real.rpow_pos_of_pos pos ε),
    Real.log_rpow pos,mul_comm ε]

theorem uniform (hs : PrimeSet S) (hp : p.Prime) (out : p ∉ S) :
    ∃ f : ℝ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, Good S p M ε (f M)) ∧
      Tendsto (fun M => ratio (f M)) atTop (nhds 0) := by
  let A (M : ℝ) := (Iic ⌊(p:ℝ)*M⌋₊).filter fun m => ∃ ε, Good S p M ε m
  have chooseMin (M : ℝ) : ∃ m : ℕ, (A M).Nonempty →
      m ∈ A M ∧ ∀ j ∈ A M, ratio m ≤ ratio j := by
    by_cases h : (A M).Nonempty
    · obtain ⟨m,a,b⟩ := exists_min_image (A M) ratio h
      exact ⟨m,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose f hf using chooseMin
  have g (ε : ℝ) (e : 0 < ε) : ∀ᶠ M in atTop, Good S p M ε (f M) := by
    filter_upwards [spMod hs hp out ε e,eventually_gt_atTop (1:ℝ)] with M h hm
    obtain ⟨m,t⟩ := h
    have mem : m ∈ A M := mem_filter.mpr ⟨mem_Iic.mpr (Nat.le_floor t.upper.le),ε,t⟩
    obtain ⟨a,b⟩ := hf M ⟨m,mem⟩
    obtain ⟨δ,w⟩ := (mem_filter.mp a).2
    have r := (b m mem).trans ((ratio_le (hm.trans_le t.lower) ε).mpr t.small)
    exact { w with small := (ratio_le (hm.trans_le w.lower) ε).mp r }
  refine ⟨f,g,Metric.tendsto_nhds.mpr ?_⟩
  intro ε e
  filter_upwards [g (ε/2) (half_pos e),eventually_gt_atTop (1:ℝ)] with M t hm
  have l := hm.trans_le t.lower
  have b : 0 ≤ ratio (f M) := div_nonneg
    (log_nonneg (by exact_mod_cast t.period_pos)) (log_pos l).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg b]
  exact ((ratio_le l _).mpr t.small).trans_lt (half_lt_self e)

end I4Base.Moduli
