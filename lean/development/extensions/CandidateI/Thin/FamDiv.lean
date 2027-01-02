import CandidateI.Thin.Families

/-!
# Lemma `thinfam`(iii) (divisibility by the moduli of all families but one)

Article I, Lemma `thinfam`(iii) (`papers/I/thin.tex`), with the objects of
`CandidateI.Thin.Families`:

> For all sufficiently large `H`, every `s ∈ 𝒮` with `B ≤ s ≤ 2JH` is divisible by some
> `D_{j,i}` for all `j` except at most one, and for all `j` if `p^{ν_p(s)} ≤ q` or
> `ν_p(s) log p ≥ cM`.

`fam_iii` is this statement, with `M = log H`, `B = H/M^{|S|+2}`, `D_{j,i} = D(b'_{j,i})` and the
families `j < N` given by `FamChoice`. The printed proof argues by contradiction along a
sequence `H → ∞` and uses compactness. Here the compactness is used once, in a uniform form
(`eventually_mem`): an open set containing `Λ` contains `x(s)` for all large `s ∈ 𝒮`. It is
applied to `W_j ∪ W_{j'}` (pairs of families, `W_j` the open set of points above
`(1 − κ_j/2) b_{j,i}` for some `i`) and to `⋂_j W_j ∪ {x_p > δ}`, where `δ > 0` bounds `x_p`
from below on the compact set `Λ \ ⋂_j W_j` (disjoint from `{x_p = 0}` by (ii)). The case
`ν_p(s) log p ≥ cM` needs no compactness: then `x_p(s) ≥ cM/log(2JH) ≥ τ_1` for large `H`, and
the broad anchor applies. The divisibility step is the printed one (`κ_j M ≥ 2 s₀ log M`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Fam

open Filter Topology

noncomputable section

variable (S : Finset ℕ)

/-- `W_j`: points above `(1 − κ/2) b_{j,i}` (where `b_{j,i}` is positive) for some `i`. -/
def Wset (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ κ : ℝ) : Set (S → ℝ) :=
  ⋃ i, ⋂ ℓ, {y | 0 < anchor S pS xt ν τ i ℓ → (1 - κ / 2) * anchor S pS xt ν τ i ℓ < y ℓ}

theorem Wset_open (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ κ : ℝ) :
    IsOpen (Wset S pS xt ν τ κ) := by
  refine isOpen_iUnion fun i => isOpen_iInter_of_finite fun ℓ => ?_
  by_cases hb : 0 < anchor S pS xt ν τ i ℓ
  · simp only [hb, true_implies]
    exact isOpen_lt continuous_const (continuous_apply ℓ)
  · simp only [hb, false_implies, Set.ofPred_true]
    exact isOpen_univ

theorem regions_sub_Wset (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) {ν τ κ : ℝ} (hκ : 0 < κ) :
    regions S pS xt ν τ ⊆ Wset S pS xt ν τ κ := by
  intro y hy
  obtain ⟨i, hi⟩ := regions_sub_W S pS xt ν τ hκ hy
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iInter.mpr fun ℓ => hi ℓ⟩

/-- `B → ∞`. -/
theorem Bscale_tendsto : Tendsto (Bscale S) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro K
  have h := (Real.isLittleO_pow_log_id_atTop (n := S.card + 2)).bound
    (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop (Real.exp 1)] with H hH hH1
  have hH0 : 0 < H := lt_trans (Real.exp_pos 1) hH1
  have hlog : 1 < Real.log H := by rw [Real.lt_log_iff_exp_lt hH0]; exact hH1
  have hp : 0 < Real.log H ^ (S.card + 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, id_eq, abs_of_pos hH0] at hH
  unfold Bscale
  rw [le_div_iff₀ hp]
  calc K * Real.log H ^ (S.card + 2) ≤ (|K| + 1) * Real.log H ^ (S.card + 2) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hp.le
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * H) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = H := by
        have hK1 : |K| + 1 ≠ 0 := by positivity
        field_simp

variable (hS : ∀ ℓ ∈ S, ℓ.Prime)

include hS in
/-- The divisibility step of (iii): if `x(s) ∈ W_j`, `s ≥ B` and `κ M ≥ 2 s₀ log M`, then
some `D(b'_{j,i})` divides `s`. -/
theorem dvd_of_W (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) {ν τ κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) {H : ℝ} (hH0 : 0 < H) (hH : 1 < Real.log H)
    (hκM : 2 * ((S.card : ℝ) + 2) * Real.log (Real.log H) ≤ κ * Real.log H)
    {s : ℕ} (hs : s ≠ 0) (hsS : s.primeFactors ⊆ S) (hB0 : 0 < Bscale S H)
    (hB : Bscale S H ≤ s) (hls : 0 < Real.log (s : ℝ))
    (hW : xvec S s ∈ Wset S pS xt ν τ κ) :
    ∃ i, Dfun S (bprime S pS xt ν τ κ i) (Real.log H) ∣ s := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hW
  refine ⟨i, dvd_of_le S hS hs hsS fun ℓ => ?_⟩
  have hi' : 0 < anchor S pS xt ν τ i ℓ →
      (1 - κ / 2) * anchor S pS xt ν τ i ℓ < xvec S s ℓ := Set.mem_iInter.mp hi ℓ
  have hb : bprime S pS xt ν τ κ i ℓ = (1 - κ) * anchor S pS xt ν τ i ℓ := by
    simp [bprime, Pi.smul_apply, smul_eq_mul]
  rw [hb]
  generalize anchor S pS xt ν τ i ℓ = a at hi' ⊢
  have hM0 : 0 < Real.log H := by linarith
  have hlogM : 0 ≤ Real.log (Real.log H) := Real.log_nonneg hH.le
  have hx : (s.factorization ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) =
      xvec S s ℓ * Real.log (s : ℝ) := by
    unfold xvec
    rw [div_mul_cancel₀ _ hls.ne']
  have hlogB : Real.log (Bscale S H) =
      Real.log H - ((S.card : ℝ) + 2) * Real.log (Real.log H) := by
    unfold Bscale
    rw [Real.log_div hH0.ne' (pow_ne_zero _ hM0.ne'), Real.log_pow, Nat.cast_add,
      Nat.cast_ofNat]
  have hlsB : Real.log (Bscale S H) ≤ Real.log (s : ℝ) := Real.log_le_log hB0 hB
  rw [hx]
  by_cases ha : 0 < a
  · have h1 := hi' ha
    have k1 : 0 ≤ κ * Real.log H - 2 * ((S.card : ℝ) + 2) * Real.log (Real.log H) := by linarith
    have k2 : 0 ≤ κ * (((S.card : ℝ) + 2) * Real.log (Real.log H)) :=
      mul_nonneg hκ0 (mul_nonneg (by positivity) hlogM)
    have k3 : (1 - κ / 2) * a * (Real.log H - ((S.card : ℝ) + 2) * Real.log (Real.log H)) -
        (1 - κ) * a * Real.log H =
        a * ((κ * Real.log H - 2 * ((S.card : ℝ) + 2) * Real.log (Real.log H)) / 2 +
          κ * (((S.card : ℝ) + 2) * Real.log (Real.log H)) / 2) := by ring
    have k4 : 0 ≤ a * ((κ * Real.log H - 2 * ((S.card : ℝ) + 2) * Real.log (Real.log H)) / 2 +
          κ * (((S.card : ℝ) + 2) * Real.log (Real.log H)) / 2) :=
      mul_nonneg ha.le (by linarith)
    have ha' : 0 ≤ (1 - κ / 2) * a := mul_nonneg (by linarith) ha.le
    calc (1 - κ) * a * Real.log H
        ≤ (1 - κ / 2) * a * (Real.log H - ((S.card : ℝ) + 2) * Real.log (Real.log H)) := by
          linarith
      _ ≤ (1 - κ / 2) * a * Real.log (s : ℝ) := by
          rw [← hlogB]
          exact mul_le_mul_of_nonneg_left hlsB ha'
      _ ≤ xvec S s ℓ * Real.log (s : ℝ) := mul_le_mul_of_nonneg_right h1.le hls.le
  · have h1 : (1 - κ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp ha)
    have h2 : (1 - κ) * a * Real.log H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hM0.le
    have h3 : 0 ≤ xvec S s ℓ * Real.log (s : ℝ) := by
      rw [← hx]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    linarith

variable {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ)
  (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)

include hS hT htr in
/-- **Lemma `thinfam`(iii).** For all large `H`, every `s ∈ 𝒮` with `B ≤ s ≤ 2JH` is divisible
by some `D_{j,i}` for all `j < N` except at most one, and for all `j < N` if `p^{ν_p(s)} ≤ q` or
`ν_p(s) log p ≥ cM` (`M = log H`). -/
theorem fam_iii {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) (q : ℕ) {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ H : ℝ in atTop, ∀ s ∈ T, Bscale S H ≤ s → (s : ℝ) ≤ 2 * J * H →
      ((Finset.range N).filter (fun j =>
          ¬ ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s)).card ≤ 1 ∧
      (((pS : ℕ) ^ s.factorization pS ≤ q ∨
          c * Real.log H ≤ (s.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ)) →
        ∀ j < N, ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s) := by
  classical
  let W : ℕ → Set (S → ℝ) := fun j => Wset S pS xt (ν j) (τ j) (κ j)
  have hWo : ∀ j, IsOpen (W j) := fun j => Wset_open S pS xt _ _ _
  have hOW : ∀ j < N, regions S pS xt (ν j) (τ j) ⊆ W j :=
    fun j hj => regions_sub_Wset S pS xt (hF.κ_pos j hj)
  -- pairs of families
  have hB : ∀ᶠ s in atTop ⊓ 𝓟 T, ∀ j ∈ Finset.range N, ∀ j' ∈ Finset.range N, j ≠ j' →
      xvec S s ∈ W j ∪ W j' := by
    rw [Filter.eventually_all_finset]
    intro j hj
    rw [Filter.eventually_all_finset]
    intro j' hj'
    by_cases hjj : j = j'
    · exact Filter.Eventually.of_forall fun s h => absurd hjj h
    · refine (eventually_mem S hS hT ((hWo j).union (hWo j')) fun y hy => ?_).mono
        fun s hs _ => hs
      by_contra hn
      rw [Set.mem_union, not_or] at hn
      exact hjj (fam_ii S hS hT pS xt hF hy (Finset.mem_range.mp hj) (Finset.mem_range.mp hj')
        (fun h => hn.1 (hOW j (Finset.mem_range.mp hj) h))
        (fun h => hn.2 (hOW j' (Finset.mem_range.mp hj') h)))
  -- small `x_p`
  let Wall : Set (S → ℝ) := ⋂ j ∈ Finset.range N, W j
  have hWallo : IsOpen Wall := isOpen_biInter_finset fun j _ => hWo j
  obtain ⟨δ, hδ, hδΛ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ limSupport S T, y ∉ Wall → δ < y pS := by
    by_cases hne : (limSupport S T \ Wall).Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := ((limSupport_compact S hS hT).diff hWallo).exists_isMinOn hne
        (continuous_apply pS).continuousOn
      have hpos : 0 < y₀ pS := by
        refine lt_of_le_of_ne ((limSupport_sub S hS hT hy₀.1).1 pS) fun h => hy₀.2 ?_
        refine Set.mem_iInter₂.mpr fun j hj => hOW j (Finset.mem_range.mp hj) ?_
        exact fam_ii_all S hS hT pS xt htr hF hy₀.1 (Or.inl h.symm) (Finset.mem_range.mp hj)
      refine ⟨y₀ pS / 2, by linarith, fun y hy hyW => ?_⟩
      have := isMinOn_iff.mp hmin y ⟨hy, hyW⟩
      linarith
    · exact ⟨1, one_pos, fun y hy hyW => absurd ⟨y, hy, hyW⟩ hne⟩
  have hC : ∀ᶠ s in atTop ⊓ 𝓟 T, xvec S s pS ≤ δ → xvec S s ∈ Wall := by
    have hU : IsOpen (Wall ∪ {y | δ < y pS}) :=
      hWallo.union (isOpen_lt continuous_const (continuous_apply pS))
    refine (eventually_mem S hS hT hU fun y hy => ?_).mono fun s hs hle => ?_
    · by_cases hyW : y ∈ Wall
      · exact Or.inl hyW
      · exact Or.inr (hδΛ y hy hyW)
    · rcases hs with h | h
      · exact h
      · exact absurd h (not_lt.mpr hle)
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp (hB.and hC))
  -- asymptotics in `H`
  set K : ℝ := max (max (s₁ : ℝ) 2) (Real.exp (Real.log q / δ)) with hK
  have hE2 : ∀ᶠ H : ℝ in atTop, τ 0 * (Real.log (2 * J) + Real.log H) ≤ c * Real.log H := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
      (τ 0 * Real.log (2 * J) / (c - τ 0))] with H hH
    rw [div_le_iff₀ (by linarith [hF.τc])] at hH
    nlinarith
  have hE3 : ∀ᶠ H : ℝ in atTop, ∀ j ∈ Finset.range N,
      2 * ((S.card : ℝ) + 2) * Real.log (Real.log H) ≤ κ j * Real.log H := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hκj := hF.κ_pos j (Finset.mem_range.mp hj)
    have hs0 : (0 : ℝ) < 2 * ((S.card : ℝ) + 2) := by positivity
    have h := ((Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound
      (div_pos hκj hs0))
    filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1] with H hH hH1
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs] at hH
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log H)] at hH
    have hs0' : 2 * ((S.card : ℝ) + 2) ≠ 0 := hs0.ne'
    have e : 2 * ((S.card : ℝ) + 2) * (κ j / (2 * ((S.card : ℝ) + 2)) * Real.log H) =
        κ j * Real.log H := by field_simp
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hH) hs0.le
    linarith
  filter_upwards [(Bscale_tendsto S).eventually_ge_atTop K, hE2, hE3,
    eventually_gt_atTop (Real.exp 1)] with H hKH hE2H hE3H hH1
  intro s hsT hBs hs2JH
  have hH0 : 0 < H := lt_trans (Real.exp_pos 1) hH1
  have hlog : 1 < Real.log H := by rw [Real.lt_log_iff_exp_lt hH0]; exact hH1
  have hK1 : (s₁ : ℝ) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : (2 : ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : Real.exp (Real.log q / δ) ≤ K := le_max_right _ _
  have hBpos : 0 < Bscale S H := by linarith
  have hss₁ : s₁ ≤ s := by exact_mod_cast hK1.trans (hKH.trans hBs)
  have hs2 : 2 ≤ s := by exact_mod_cast hK2.trans (hKH.trans hBs)
  obtain ⟨hBB, hCC⟩ := hs₁ s hss₁ hsT
  have hsne : s ≠ 0 := by omega
  have hsS := (hT s hsT).2
  have hls : 0 < Real.log (s : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hdiv : ∀ j < N, xvec S s ∈ W j →
      ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s := fun j hj hW =>
    dvd_of_W S hS pS xt (hF.κ_pos j hj).le (by linarith [hF.kappa_le_one S pS xt hc hj]) hH0
      hlog (hE3H j (Finset.mem_range.mpr hj)) hsne hsS hBpos hBs hls hW
  refine ⟨?_, ?_⟩
  · rw [Finset.card_le_one]
    intro j hj j' hj'
    rw [Finset.mem_filter] at hj hj'
    by_contra hne
    rcases hBB j hj.1 j' hj'.1 hne with h | h
    · exact hj.2 (hdiv j (Finset.mem_range.mp hj.1) h)
    · exact hj'.2 (hdiv j' (Finset.mem_range.mp hj'.1) h)
  · intro hcl j hj
    apply hdiv j hj
    rcases hcl with hq' | hcM
    · have h1 : (s.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ) ≤ Real.log q := by
        rw [← Real.log_pow]
        refine Real.log_le_log (pow_pos (by exact_mod_cast (hS pS pS.2).pos) _) ?_
        exact_mod_cast hq'
      have h2 : Real.log q / δ ≤ Real.log (Bscale S H) := by
        have := Real.log_le_log (Real.exp_pos _) (hK3.trans hKH)
        rwa [Real.log_exp] at this
      have h3 : Real.log (Bscale S H) ≤ Real.log (s : ℝ) := Real.log_le_log hBpos hBs
      have h4 : Real.log q ≤ δ * Real.log (s : ℝ) := by
        rw [div_le_iff₀ hδ] at h2
        nlinarith
      have hxp : xvec S s pS ≤ δ := by
        unfold xvec
        rw [div_le_iff₀ hls]
        linarith
      exact Set.mem_iInter₂.mp (hCC hxp) j (Finset.mem_range.mpr hj)
    · have h1 : Real.log (s : ℝ) ≤ Real.log (2 * J) + Real.log H := by
        rw [← Real.log_mul (mul_pos two_pos hJ).ne' hH0.ne']
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) hs2JH
      have hxp : τ 0 ≤ xvec S s pS := by
        unfold xvec
        rw [le_div_iff₀ hls]
        nlinarith [hF.τ0]
      refine Set.mem_iUnion.mpr ⟨Fin.last g, Set.mem_iInter.mpr fun ℓ => ?_⟩
      show 0 < anchor S pS xt (ν j) (τ j) (Fin.last g) ℓ →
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

end CandidateI.Thin.Fam
