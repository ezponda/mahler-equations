import ArticleOne.I4ContactoAngleInteriorCost
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

theorem chooseAreaConstants {C g : ℝ} (pC : 0 < C) (hg : g < 1) :
    ∃ (K : ℕ) (lam eta c : ℝ), 1 < K ∧ 0 < lam ∧ lam < 1 ∧ 0 < eta ∧ 0 < c ∧
      ∀ e A : ℝ, 0 < e → e < eta →
        (K:ℝ)^(1-g) ≤ C*(A+1+K*lam^(1-g)*log (2/lam)+K*e^(1-g)*log (4/e)) →
        c ≤ A := by
  let b := 1-g
  have pb : 0 < b := sub_pos.mpr hg
  have lt0 (k : ℝ) (pk : 0 < k) :
      Tendsto (fun x : ℝ => x^b*log (k/x)) (𝓝[>] 0) (𝓝 0) := by
    have r := (continuousAt_rpow_const 0 b (Or.inr pb.le)).continuousWithinAt (s:=Ioi 0) |>.tendsto
    have r' : Tendsto (fun x : ℝ => x^b) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_rpow pb.ne'] using r
    have q := tendsto_log_mul_rpow_nhdsGT_zero pb
    have v := (r'.const_mul (log k)).sub q
    apply (show Tendsto (fun x : ℝ => log k*x^b-log x*x^b) (𝓝[>] 0) (𝓝 0) by simpa using v).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have p : 0 < x := hx
    rw [log_div pk.ne' p.ne']
    ring
  have power := (tendsto_rpow_atTop pb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK,large⟩ := ((eventually_gt_atTop 1).and
    (power.eventually_gt_atTop (4*C))).exists
  have hK' : (0:ℝ) < K := by positivity
  have h₁ := (lt0 2 (by norm_num)).const_mul (K:ℝ)
  have tail : ∀ᶠ x in 𝓝[>] (0:ℝ), (K:ℝ)*(x^b*log (2/x)) < 1 := by
    exact (by simpa only [mul_zero] using h₁ : Tendsto (fun x : ℝ => (K:ℝ)*(x^b*log (2/x))) (𝓝[>] 0) (𝓝 0)).eventually (gt_mem_nhds one_pos)
  have ep : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have eh : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)
  obtain ⟨lam,l,pr,hr⟩ := (tail.and (ep.and eh)).exists
  have h₂ := (lt0 4 (by norm_num)).const_mul (K:ℝ)
  have t₂ : ∀ᶠ x in 𝓝[>] (0:ℝ), (K:ℝ)*(x^b*log (4/x)) < 1 := by
    exact (by simpa only [mul_zero] using h₂ : Tendsto (fun x : ℝ => (K:ℝ)*(x^b*log (4/x))) (𝓝[>] 0) (𝓝 0)).eventually (gt_mem_nhds one_pos)
  obtain ⟨eta,pEta,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp t₂
  refine ⟨K,lam,eta,1,hK,pr,hr,pEta,one_pos,?_⟩
  intro e A pe up bound
  have s := small ⟨pe,up⟩
  have q : 4*C < (K:ℝ)^b := large
  have ar : 4 < A+1+K*lam^b*log (2/lam)+K*e^b*log (4/e) := by
    apply lt_of_mul_lt_mul_left _ pC.le
    simpa only [mul_comm C (4:ℝ)] using q.trans_le bound
  have l' : (K:ℝ)*lam^b*log (2/lam) < 1 := by rw [mul_assoc];exact l
  have s' : (K:ℝ)*e^b*log (4/e) < 1 := by rw [mul_assoc];exact s
  linarith only [ar,l',s']
