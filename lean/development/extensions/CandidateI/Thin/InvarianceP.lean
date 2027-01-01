import CandidateI.Thin.Invariance

/-!
# Lemma `thininv`(b), second assertion: `Λ(PU) ⊂ Λ(U)`, equality for monomials

Article I-R9, Lemma `thininv`(b) (`paper/thin.tex`), on the model of `CandidateI.Thin.Invariance`.
`P` is a power series with finitely many monomials (a polynomial), and `PU` is the image of `U`
under entrywise multiplication by `P` (`mulVec P`).

* `xvec_mul_close`: `|x(sf)_ℓ − x(s)_ℓ| ≤ log f / log s` (the printed `O(1/log s)`).
* `limSupport_sub_mul`: if every `t ∈ T'` is `s f` with `s ∈ T` and `f` in a finite set of
  positive integers, then `Λ(T') ⊂ Λ(T)`.
* `limSupport_sub_of_mul`: if `s f₀ ∈ T'` for every `s ∈ T`, then `Λ(T) ⊂ Λ(T')`.
* `lam_mul_sub`, `lam_monomial`: the printed statements.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Fam

open Filter Topology

variable (S : Finset ℕ)

theorem dil_add (a b : S →₀ ℕ) : dil S (a + b) = dil S a * dil S b := by
  unfold dil
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem log_factor_le (hS : ∀ ℓ ∈ S, ℓ.Prime) {s : ℕ} (hs : s ≠ 0) (ℓ : S) :
    (s.factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ) ≤ Real.log (s : ℝ) := by
  have hℓ : (0 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast (hS ℓ ℓ.2).pos
  rw [← Real.log_pow]
  refine Real.log_le_log (pow_pos hℓ _) ?_
  exact_mod_cast Nat.ordProj_le (ℓ : ℕ) hs

theorem xvec_mul_close (hS : ∀ ℓ ∈ S, ℓ.Prime) {s f : ℕ} (hs : 1 < s) (hf : f ≠ 0) (ℓ : S) :
    |xvec S (s * f) ℓ - xvec S s ℓ| ≤ Real.log (f : ℝ) / Real.log (s : ℝ) := by
  have hs0 : s ≠ 0 := by omega
  have ha : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs)
  have hb : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hf)
  have hℓ : 0 ≤ Real.log ((ℓ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (hS ℓ ℓ.2).one_lt.le)
  set a := Real.log (s : ℝ)
  set b := Real.log (f : ℝ)
  set A := (s.factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ)
  set B := (f.factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ)
  have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hℓ
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hℓ
  have hAa : A ≤ a := log_factor_le S hS hs0 ℓ
  have hBb : B ≤ b := log_factor_le S hS hf ℓ
  have e1 : xvec S (s * f) ℓ = (A + B) / (a + b) := by
    simp only [xvec, A, B, a, b]
    rw [Nat.factorization_mul hs0 hf, Finsupp.add_apply, Nat.cast_add, add_mul, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hs0) (by exact_mod_cast hf)]
  have e2 : xvec S s ℓ = A / a := rfl
  rw [e1, e2]
  set u := (A + B) / (a + b)
  set v := A / a
  have hu : u * (a + b) = A + B := div_mul_cancel₀ _ (by linarith)
  have hv : v * a = A := div_mul_cancel₀ _ ha.ne'
  have hu1 : u ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have e : (u - v) * a = B - u * b := by
    rw [sub_mul, hv]
    linear_combination hu
  rw [le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul, e, abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hb, mul_nonneg hu0 hb]

/-- `Λ(T') ⊂ Λ(T)` if every element of `T'` is `s f` with `s ∈ T` and `f` in a finite set of
positive integers. -/
theorem limSupport_sub_mul (hS : ∀ ℓ ∈ S, ℓ.Prime) {T T' : Set ℕ} {F : Finset ℕ}
    (hF0 : ∀ f ∈ F, f ≠ 0) (h : ∀ t ∈ T', ∃ s ∈ T, ∃ f ∈ F, t = s * f) :
    limSupport S T' ⊆ limSupport S T := by
  classical
  intro y hy
  choose! σ hσT φ hφF hσφ using h
  set K : ℕ := F.sup id + 1
  have hφK : ∀ t ∈ T', φ t < K := fun t ht =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (hφF t ht))
  have hT' : T' ∈ atTop ⊓ 𝓟 T' := mem_inf_of_right (mem_principal_self T')
  have hσtop : Tendsto σ (atTop ⊓ 𝓟 T') atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [mem_inf_of_left (eventually_ge_atTop (b * K)), hT'] with t hbt ht
    by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 := hφK t ht
    have h2 : σ t * φ t < b * K := mul_lt_mul'' hlt h1 (Nat.zero_le _) (Nat.zero_le _)
    rw [← hσφ t ht] at h2
    omega
  have hσ : Tendsto σ (atTop ⊓ 𝓟 T') (atTop ⊓ 𝓟 T) := by
    refine tendsto_inf.mpr ⟨hσtop, tendsto_principal.mpr ?_⟩
    filter_upwards [hT'] with t ht using hσT t ht
  have hlog : Tendsto (fun t => Real.log (σ t : ℝ)) (atTop ⊓ 𝓟 T') atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hσtop)
  rw [limSupport, Set.mem_ofPred_eq, mapClusterPt_iff_frequently] at hy ⊢
  intro W hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  set C := Real.log ((K : ℕ) : ℝ)
  have hC : 0 ≤ C := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (F.sup id))
  have hev : ∀ᶠ t in atTop ⊓ 𝓟 T', dist (xvec S t) (xvec S (σ t)) < ε / 2 := by
    filter_upwards [hlog.eventually_gt_atTop (2 * C / ε + 1), hT'] with t hlt ht
    have hpos : 0 < Real.log (σ t : ℝ) := by
      have : 0 ≤ 2 * C / ε := by positivity
      linarith
    have hσ1 : 1 < σ t := by
      by_contra hle
      replace hle := not_lt.mp hle
      have : (σ t : ℝ) ≤ 1 := by exact_mod_cast hle
      have := Real.log_nonpos (Nat.cast_nonneg _) this
      linarith
    rw [dist_pi_lt_iff (by positivity)]
    intro ℓ
    have e3 : xvec S t ℓ = xvec S (σ t * φ t) ℓ := by rw [← hσφ t ht]
    rw [Real.dist_eq, e3]
    have hφ0 : φ t ≠ 0 := hF0 _ (hφF t ht)
    refine lt_of_le_of_lt (xvec_mul_close S hS hσ1 hφ0 ℓ) ?_
    have hφC : Real.log (φ t : ℝ) ≤ C := Real.log_le_log
      (by exact_mod_cast Nat.pos_of_ne_zero hφ0) (by exact_mod_cast (hφK t ht).le)
    rw [div_lt_iff₀ hpos]
    have h3 : 2 * C / ε * ε = 2 * C := div_mul_cancel₀ _ hε.ne'
    nlinarith [mul_lt_mul_of_pos_left hlt hε]
  have hfr : ∃ᶠ t in atTop ⊓ 𝓟 T', xvec S (σ t) ∈ W := by
    refine ((hy (Metric.ball y (ε / 2)) (Metric.ball_mem_nhds y (by positivity))).and_eventually
      hev).mono fun t ⟨h1, h2⟩ => hball ?_
    rw [Metric.mem_ball] at h1 ⊢
    calc dist (xvec S (σ t)) y ≤ dist (xvec S (σ t)) (xvec S t) + dist (xvec S t) y :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm]; exact add_lt_add h2 h1
      _ = ε := by ring
  exact hσ.frequently hfr

/-- `Λ(T) ⊂ Λ(T')` if `s f₀ ∈ T'` for every `s ∈ T`. -/
theorem limSupport_sub_of_mul (hS : ∀ ℓ ∈ S, ℓ.Prime) {T T' : Set ℕ} {f₀ : ℕ} (hf₀ : f₀ ≠ 0)
    (h : ∀ s ∈ T, s * f₀ ∈ T') : limSupport S T ⊆ limSupport S T' := by
  intro y hy
  have hT : T ∈ atTop ⊓ 𝓟 T := mem_inf_of_right (mem_principal_self T)
  have hmtop : Tendsto (fun s => s * f₀) (atTop ⊓ 𝓟 T) atTop :=
    (tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_right s (Nat.pos_of_ne_zero hf₀))
      tendsto_id).mono_left inf_le_left
  have hm : Tendsto (fun s => s * f₀) (atTop ⊓ 𝓟 T) (atTop ⊓ 𝓟 T') := by
    refine tendsto_inf.mpr ⟨hmtop, tendsto_principal.mpr ?_⟩
    filter_upwards [hT] with s hs using h s hs
  have hlog : Tendsto (fun s : ℕ => Real.log (s : ℝ)) (atTop ⊓ 𝓟 T) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.mono_left inf_le_left)
  rw [limSupport, Set.mem_ofPred_eq, mapClusterPt_iff_frequently] at hy ⊢
  intro W hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  set C := Real.log (f₀ : ℝ)
  have hC : 0 ≤ C := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hf₀)
  have hev : ∀ᶠ s in atTop ⊓ 𝓟 T, dist (xvec S (s * f₀)) (xvec S s) < ε / 2 := by
    filter_upwards [hlog.eventually_gt_atTop (2 * C / ε + 1)] with s hlt
    have hpos : 0 < Real.log (s : ℝ) := by
      have : 0 ≤ 2 * C / ε := by positivity
      linarith
    have hs1 : 1 < s := by
      by_contra hle
      replace hle := not_lt.mp hle
      have : (s : ℝ) ≤ 1 := by exact_mod_cast hle
      have := Real.log_nonpos (Nat.cast_nonneg _) this
      linarith
    rw [dist_pi_lt_iff (by positivity)]
    intro ℓ
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (xvec_mul_close S hS hs1 hf₀ ℓ) ?_
    rw [div_lt_iff₀ hpos]
    have h3 : 2 * C / ε * ε = 2 * C := div_mul_cancel₀ _ hε.ne'
    nlinarith [mul_lt_mul_of_pos_left hlt hε]
  have hfr : ∃ᶠ s in atTop ⊓ 𝓟 T, xvec S (s * f₀) ∈ W := by
    refine ((hy (Metric.ball y (ε / 2)) (Metric.ball_mem_nhds y (by positivity))).and_eventually
      hev).mono fun s ⟨h1, h2⟩ => hball ?_
    rw [Metric.mem_ball] at h1 ⊢
    calc dist (xvec S (s * f₀)) y ≤ dist (xvec S (s * f₀)) (xvec S s) + dist (xvec S s) y :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := by ring
  exact hm.frequently hfr

variable {K : Type*} [Field K] {Θ : Type*}

/-- Entrywise multiplication by `P`. -/
noncomputable def mulVec (P : MvPowerSeries S K) :
    (Θ →₀ MvPowerSeries S K) →ₗ[K] (Θ →₀ MvPowerSeries S K) :=
  Finsupp.mapRange.linearMap (LinearMap.mulLeft K P)

theorem mulVec_apply (P : MvPowerSeries S K) (u : Θ →₀ MvPowerSeries S K) (θ : Θ) :
    mulVec S P u θ = P * u θ := by
  simp [mulVec]

theorem supp_mulVec (P : MvPowerSeries S K) (u : Θ →₀ MvPowerSeries S K) :
    ∀ n ∈ supp S K Θ (mulVec S P u), ∃ s ∈ supp S K Θ u, ∃ e, MvPowerSeries.coeff e P ≠ 0 ∧
      n = s * dil S e := by
  classical
  rintro n ⟨θ, c, hc, rfl⟩
  rw [mulVec_apply, MvPowerSeries.coeff_mul] at hc
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hpc : p.1 + p.2 = c := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  refine ⟨dil S p.2, ⟨θ, p.2, right_ne_zero_of_mul hp0, rfl⟩, p.1, left_ne_zero_of_mul hp0, ?_⟩
  rw [← hpc, dil_add, mul_comm]

/-- **Lemma `thininv`(b)**, second assertion: `Λ(PU) ⊂ Λ(U)` for a polynomial `P`. -/
theorem lam_mul_sub (hS : ∀ ℓ ∈ S, ℓ.Prime) (P : MvPowerSeries S K)
    (hP : {a | MvPowerSeries.coeff a P ≠ 0}.Finite) (U : Submodule K (Θ →₀ MvPowerSeries S K)) :
    Lam S K Θ (U.map (mulVec S P)) ⊆ Lam S K Θ U := by
  classical
  unfold Lam
  refine limSupport_sub_mul S hS (F := hP.toFinset.image (dil S)) ?_ ?_
  · intro f hf
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
    exact dil_ne_zero S hS e
  · intro t ht
    obtain ⟨w, hw, ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨s, hs, e, he, rfl⟩ := supp_mulVec S P u t ht
    exact ⟨s, Set.mem_iUnion₂.mpr ⟨u, hu, hs⟩, dil S e,
      Finset.mem_image.mpr ⟨e, hP.mem_toFinset.mpr he, rfl⟩, rfl⟩

/-- **Lemma `thininv`(b)**, monomials: `Λ(X^e U) = Λ(U)`. -/
theorem lam_monomial (hS : ∀ ℓ ∈ S, ℓ.Prime) (e : S →₀ ℕ)
    (U : Submodule K (Θ →₀ MvPowerSeries S K)) :
    Lam S K Θ (U.map (mulVec S (MvPowerSeries.monomial e 1))) = Lam S K Θ U := by
  classical
  apply le_antisymm
  · refine lam_mul_sub S hS _ ((Set.finite_singleton e).subset fun a ha =>
      Set.mem_singleton_iff.mpr ?_) U
    by_contra hne
    exact ha (by rw [MvPowerSeries.coeff_monomial, ite_eq_right hne])
  · unfold Lam
    refine limSupport_sub_of_mul S hS (dil_ne_zero S hS e) fun s hs => ?_
    obtain ⟨u, hu, θ, a, ha, rfl⟩ := Set.mem_iUnion₂.mp hs
    refine Set.mem_iUnion₂.mpr ⟨mulVec S (MvPowerSeries.monomial e 1) u,
      Submodule.mem_map_of_mem hu, θ, e + a, ?_, ?_⟩
    · rw [mulVec_apply, MvPowerSeries.coeff_add_monomial_mul, one_mul]
      exact ha
    · rw [dil_add, mul_comm]

end CandidateI.Thin.Fam
