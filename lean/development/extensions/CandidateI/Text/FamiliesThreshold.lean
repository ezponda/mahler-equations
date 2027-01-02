import CandidateI.Trace.PrintedFamilies

/-!
# Remark 9.15 (3), Lemma 9.6 (iii): how its threshold depends on the compactness argument

Article I, Remark 9.15 (`thineff`), item (3): "The remaining thresholds, in Lemmas 9.6 (iii), … depend on the
compactness argument of Lemma 9.6 …". For Lemma 9.6 (iii) this module gives a
threshold in terms of one value of a rate of convergence. The proof is direct, not the printed one by
contradiction, and no other module uses it.

The compactness argument gives one datum about the support `𝒮`, the rate at which the points `x(s)` approach
the limiting support `Λ`: a function `R` such that every `s ∈ 𝒮` with `s ≥ R(δ)` has `x(s)` within `δ` of a
point of `Λ` in every coordinate (`Rate`). `rate_exists` is the compactness argument; it gives no formula for
`R`. `families_iii_of_rate` is Lemma 9.6 (iii) at one scale `H`, under explicit inequalities in `H`, the
numbers of the families, `|S|`, `q`, `c`, `J` and the single value `R(δ)`, where `δ` is the explicit number
`accuracy`, which also uses the points of the trace; `conditions_eventually`: the inequalities hold for all large `H`.

The numbers `τ_j` are data here; their printed choice uses the minimum of `x_p` on the compact set `Λ ∖ O_j`.
Nothing is stated on the thresholds of Lemmas 9.8, 9.9 and 9.13. No external input is used.
-/

set_option autoImplicit false
open Filter CandidateI.Thin CandidateI.Thin.Fam CandidateI.Trace.PrintedFamilies

namespace CandidateI.Text.FamiliesThreshold
noncomputable section

variable (S : Finset ℕ)

/-- `R` is a rate of convergence of the points `x(s)`, `s ∈ 𝒮`, to the limiting support `Λ`. -/
def Rate (T : Set ℕ) (R : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ s ∈ T, R δ ≤ s → ∃ y ∈ limSupport S T, ∀ ℓ, |xvec S s ℓ - y ℓ| < δ

/-- The number `δ` with `1/δ = 2/τ_{N+1} + ∑ 2/(κ_j b_{j,i,ℓ})`, the sum over the positive coordinates of the
anchors of the families. -/
def accuracy (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (N : ℕ) (τ ν κ : ℕ → ℝ) : ℝ :=
  (2 / τ N + ∑ q : Fin N × Fin (g + 1) × S,
    if 0 < anchor S pS xt (ν q.1) (τ q.1) q.2.1 q.2.2 then
      2 / (κ q.1 * anchor S pS xt (ν q.1) (τ q.1) q.2.1 q.2.2) else 0)⁻¹

/-- The inequalities on the scale `H` that give Lemma 9.6 (iii); `r` stands for `R(δ)`: `M = log H`, `B = H/M^{s₀}`, `s₀ = |S| + 2`. -/
structure Conditions (c : ℝ) (N : ℕ) (τ κ : ℕ → ℝ) (q : ℕ) (J r H : ℝ) : Prop where
  log_gt : 1 < Real.log H
  two_le : 2 ≤ Bscale S H
  rate_le : r ≤ Bscale S H
  small : 2 * Real.log q ≤ τ N * Real.log (Bscale S H)
  kappa : ∀ j < N, 2 * ((S.card : ℝ) + 2) * Real.log (Real.log H) ≤ κ j * Real.log H
  large : τ 0 * (Real.log (2 * J) + Real.log H) ≤ c * Real.log H

variable (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
  (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)

include hS hT in
/-- The compactness argument: a rate exists. -/
theorem rate_exists : ∃ R : ℝ → ℝ, Rate S T R := by
  have h (δ : ℝ) : ∃ r : ℝ, 0 < δ → ∀ s ∈ T, r ≤ s → ∃ y ∈ limSupport S T, ∀ ℓ, |xvec S s ℓ - y ℓ| < δ := by
    by_cases hδ : 0 < δ
    · obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp
        (eventually_mem S hS hT Metric.isOpen_thickening (Metric.self_subset_thickening hδ _)))
      refine ⟨n, fun _ s hs le => ?_⟩
      obtain ⟨y, hy, lt⟩ := Metric.mem_thickening_iff.mp (hn s (by exact_mod_cast le) hs)
      exact ⟨y, hy, fun ℓ => by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist _ _ ℓ).trans_lt lt⟩
    · exact ⟨0, fun h => absurd h hδ⟩
  choose R hR using h
  exact ⟨R, hR⟩

section
variable {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ} (hF : FamChoice S T pS xt c N τ ν κ)
include hF

theorem accuracy_bounds : 0 < accuracy S pS xt N τ ν κ ∧ accuracy S pS xt N τ ν κ ≤ τ N / 2 ∧
    ∀ j < N, ∀ i ℓ, 0 < anchor S pS xt (ν j) (τ j) i ℓ →
      accuracy S pS xt N τ ν κ ≤ κ j / 2 * anchor S pS xt (ν j) (τ j) i ℓ := by
  have hτ : 0 < 2 / τ N := div_pos two_pos (hF.tau_pos S pS xt N le_rfl)
  let term (q : Fin N × Fin (g + 1) × S) : ℝ :=
    if 0 < anchor S pS xt (ν q.1) (τ q.1) q.2.1 q.2.2 then
      2 / (κ q.1 * anchor S pS xt (ν q.1) (τ q.1) q.2.1 q.2.2) else 0
  have pos (q) : 0 ≤ term q := by
    simp only [term]
    split_ifs with h
    · exact (div_pos two_pos (mul_pos (hF.κ_pos _ q.1.isLt) h)).le
    · exact le_rfl
  have sum : 0 ≤ ∑ q, term q := Finset.sum_nonneg fun q _ => pos q
  change 0 < (2 / τ N + ∑ q, term q)⁻¹ ∧ (2 / τ N + ∑ q, term q)⁻¹ ≤ _ ∧
    ∀ j < N, ∀ i ℓ, _ → (2 / τ N + ∑ q, term q)⁻¹ ≤ _
  refine ⟨inv_pos.mpr (by linarith), ?_, fun j hj i ℓ hb => ?_⟩
  · exact (inv_anti₀ hτ (le_add_of_nonneg_right sum)).trans_eq (inv_div _ _)
  · have e : term (⟨j, hj⟩, i, ℓ) = 2 / (κ j * anchor S pS xt (ν j) (τ j) i ℓ) := ite_eq_left hb
    have le := Finset.single_le_sum (fun q _ => pos q) (Finset.mem_univ (⟨j, hj⟩, i, ℓ))
    rw [e] at le
    exact (inv_anti₀ (div_pos two_pos (mul_pos (hF.κ_pos j hj) hb)) (by linarith)).trans_eq
      ((inv_div _ _).trans (mul_div_right_comm _ _ _))

/-- The inequalities hold for all large `H`, whatever the number `r`. -/
theorem conditions_eventually (q : ℕ) (J r : ℝ) : ∀ᶠ H : ℝ in atTop, Conditions S c N τ κ q J r H := by
  have hτN := hF.tau_pos S pS xt N le_rfl
  have large : ∀ᶠ H : ℝ in atTop, τ 0 * (Real.log (2 * J) + Real.log H) ≤ c * Real.log H := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
      (τ 0 * Real.log (2 * J) / (c - τ 0))] with H hH
    rw [div_le_iff₀ (by linarith [hF.τc])] at hH
    nlinarith
  have kappa : ∀ᶠ H : ℝ in atTop, ∀ j ∈ Finset.range N,
      2 * ((S.card : ℝ) + 2) * Real.log (Real.log H) ≤ κ j * Real.log H := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hs0 : (0 : ℝ) < 2 * ((S.card : ℝ) + 2) := by positivity
    filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound
      (div_pos (hF.κ_pos j (Finset.mem_range.mp hj)) hs0),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with H hH hH1
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs] at hH
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log H), div_mul_eq_mul_div, le_div_iff₀ hs0] at hH
    nlinarith [le_abs_self (Real.log (Real.log H))]
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1, (Bscale_tendsto S).eventually_ge_atTop 2,
    (Bscale_tendsto S).eventually_ge_atTop r,
    (Real.tendsto_log_atTop.comp (Bscale_tendsto S)).eventually_ge_atTop (2 * Real.log q / τ N),
    kappa, large] with H h1 h2 h3 h4 h5 h6
  have small : 2 * Real.log q ≤ τ N * Real.log (Bscale S H) := by
    rw [mul_comm (τ N)]
    exact (div_le_iff₀ hτN).mp h4
  exact ⟨h1, h2, h3, small, fun j hj => h5 j (Finset.mem_range.mpr hj), h6⟩

end

include hS hT htr in
/-- **Lemma 9.6 (iii) at one scale, from a rate of convergence.** For the printed families, if `H` satisfies
the explicit inequalities `Conditions` with `r = R(δ)`, `δ = accuracy`, then every `s ∈ 𝒮` with
`B ≤ s ≤ 2JH` is divisible by some `D_{j,i}` for all `j` except at most one, and for all `j` if
`p^{ν_p(s)} ≤ q` or `ν_p(s) log p ≥ c log H`. Besides the numbers of the
families, the only datum on `𝒮` is the value `R(δ)`. -/
theorem families_iii_of_rate {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} {τ ν κ : ℕ → ℝ}
    (h : PrintedChoice S T pS xt c N τ ν κ) {R : ℝ → ℝ} (hR : Rate S T R) (q : ℕ) {J : ℝ} (hJ : 0 < J)
    {H : ℝ} (hH : Conditions S c N τ κ q J (R (accuracy S pS xt N τ ν κ)) H) :
    ∀ s ∈ T, Bscale S H ≤ s → (s : ℝ) ≤ 2 * J * H →
      ((Finset.range N).filter (fun j =>
          ¬ ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s)).card ≤ 1 ∧
      (((pS : ℕ) ^ s.factorization pS ≤ q ∨
          c * Real.log H ≤ (s.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ)) →
        ∀ j < N, ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s) := by
  intro s hsT hBs hs2JH
  have hF := famChoice_of_printed S hS hT pS xt htr h
  obtain ⟨hδ, hδτ, hδb⟩ := accuracy_bounds S pS xt hF
  obtain ⟨y, hy, near⟩ := hR _ hδ s hsT (hH.rate_le.trans hBs)
  have hlog := hH.log_gt
  have hH0 : 0 < H := by
    by_contra no
    have hB : Bscale S H ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp no) (pow_nonneg (by linarith) _)
    linarith [hH.two_le]
  have hBpos : 0 < Bscale S H := by linarith [hH.two_le]
  have hs2 : 2 ≤ s := by exact_mod_cast hH.two_le.trans hBs
  have hls : 0 < Real.log (s : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hdiv : ∀ j < N, xvec S s ∈ Wset S pS xt (ν j) (τ j) (κ j) →
      ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s := fun j hj hW =>
    dvd_of_W S hS pS xt (hF.κ_pos j hj).le (by linarith [hF.kappa_le_one S pS xt hc hj]) hH0
      hlog (hH.kappa j hj) (by omega) (hT s hsT).2 hBpos hBs hls hW
  have close : ∀ j < N, y ∈ regions S pS xt (ν j) (τ j) →
      xvec S s ∈ Wset S pS xt (ν j) (τ j) (κ j) := by
    intro j hj hyj
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyj
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iInter.mpr fun ℓ hb => ?_⟩
    have h1 := (relInt_sub S _ hi).2 ℓ
    have h2 := (abs_lt.mp (near ℓ)).1
    have h3 := hδb j hj i ℓ hb
    linarith
  refine ⟨?_, fun hcl j hj => hdiv j hj ?_⟩
  · rw [Finset.card_le_one]
    intro j hj j' hj'
    rw [Finset.mem_filter, Finset.mem_range] at hj hj'
    exact fam_ii S hS hT pS xt hF hy hj.1 hj'.1 (fun m => hj.2 (hdiv j hj.1 (close j hj.1 m)))
      fun m => hj'.2 (hdiv j' hj'.1 (close j' hj'.1 m))
  rcases hcl with hq' | hcM
  · refine close j hj ?_
    by_contra no
    have h1 : (s.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ) ≤ Real.log q := by
      rw [← Real.log_pow]
      refine Real.log_le_log (pow_pos (by exact_mod_cast (hS pS pS.2).pos) _) ?_
      exact_mod_cast hq'
    have hτN := hF.tau_pos S pS xt N le_rfl
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hBpos hBs) hτN.le
    have hxp : xvec S s pS ≤ τ N / 2 := by
      unfold xvec
      rw [div_le_iff₀ hls]
      linarith [hH.small]
    have h3 := (abs_lt.mp (near pS)).1
    have h4 := hF.succ_min j hj y ⟨hy, no⟩
    have h5 := hF.tau_anti S pS xt (j + 1) N (by omega) le_rfl
    linarith
  · have h1 : Real.log (s : ℝ) ≤ Real.log (2 * J) + Real.log H := by
      rw [← Real.log_mul (mul_pos two_pos hJ).ne' hH0.ne']
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) hs2JH
    have hxp : τ 0 ≤ xvec S s pS := by
      unfold xvec
      rw [le_div_iff₀ hls]
      nlinarith [hF.τ0, hH.large]
    refine Set.mem_iUnion.mpr ⟨Fin.last g, Set.mem_iInter.mpr fun ℓ => ?_⟩
    change 0 < anchor S pS xt (ν j) (τ j) (Fin.last g) ℓ →
      (1 - κ j / 2) * anchor S pS xt (ν j) (τ j) (Fin.last g) ℓ < xvec S s ℓ
    rw [anchor_last]
    intro hpos
    simp only [Pi.smul_apply, smul_eq_mul, ep] at hpos ⊢
    by_cases hℓ : ℓ = pS
    · rw [ite_eq_left hℓ, mul_one, hℓ]
      nlinarith [hF.tau_anti S pS xt 0 j (Nat.zero_le _) hj.le, hF.tau_pos S pS xt j hj.le,
        hF.κ_pos j hj]
    · simp [hℓ] at hpos

end
end CandidateI.Text.FamiliesThreshold
