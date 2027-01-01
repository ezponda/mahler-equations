import ArticleOne.BShiftValue
noncomputable section
namespace I6B
open ArticleI Metric Real MeromorphicOn
open scoped Classical
variable {R : ℝ} {f : ℂ → ℂ}

theorem divisor_pos (hf : AnalyticOnNhd ℂ f (closedBall 0 |R|)) (nz : f 0 ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) |R|) (eq : f z = 0) :
    1 ≤ divisor f (closedBall 0 |R|) z := by
  have H : analyticOrderAt f z ≠ ⊤ := by
    intro top
    have E : f =ᶠ[nhds z] (fun _ => 0) := analyticOrderAt_eq_top.mp top
    exact nz (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_closedBall (0 : ℂ) |R|).isPreconnected hz E (by simp : (0 : ℂ) ∈ closedBall 0 |R|))
  have ne : analyticOrderAt f z ≠ 0 := fun h => ((hf z hz).analyticOrderAt_eq_zero.mp h) eq
  rw [hf.divisor_apply hz]
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp H
  rw [← hn] at ne ⊢
  change (1 : ℤ) ≤ n
  change (n : ℕ∞) ≠ 0 at ne
  simp at ne
  omega

def charge (R : ℝ) (z : ℂ) := Real.log (R * ‖(0 : ℂ) - z‖⁻¹)

theorem charge_pos (p : 0 < R) (z : ℂ) (h : z ∈ closedBall (0 : ℂ) |R|) :
    0 ≤ charge R z := by
  by_cases e : z = 0
  · simp [charge,e]
  rw [mem_closedBall,abs_of_pos p,dist_zero_right] at h
  rw [charge,zero_sub,norm_neg,← div_eq_mul_inv]
  exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr e)).mpr h)

theorem jensen_lower (p : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 |R|))
    (nz : 1 ≤ ‖f 0‖) (s : Finset ℂ) (inside : ∀ z ∈ s, z ∈ closedBall (0 : ℂ) |R|)
    (zero : ∀ z ∈ s, f z = 0) :
    ∑ z ∈ s, charge R z ≤ circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  have ne : f 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [hf.circleAverage_log_norm p.ne' ne]
  apply le_add_of_le_of_nonneg _ (Real.log_nonneg nz)
  let D := divisor f (closedBall 0 |R|)
  let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  change _ ≤ ∑ᶠ z, (D z : ℝ) * charge R z
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ S) (by
    intro z hz
    apply Finset.mem_union.mpr
    right
    simp only [S,Set.Finite.mem_toFinset,Function.mem_support]
    intro h
    exact hz (by simp [h]))]
  apply le_trans (b := ∑ z ∈ s, (D z : ℝ) * charge R z)
  · apply Finset.sum_le_sum
    intro z h
    exact le_mul_of_one_le_left (charge_pos p z (inside z h))
      (by exact_mod_cast divisor_pos hf ne (inside z h) (zero z h))
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro z hz out
  have hs : D z ≠ 0 := by
    simpa [S,Function.mem_support] using (Finset.mem_union.mp hz).resolve_left out
  have mem := D.supportWithinDomain hs
  have h : 0 ≤ D z := hf.divisor_nonneg z
  exact mul_nonneg (by exact_mod_cast h) (charge_pos p z mem)
end I6B
