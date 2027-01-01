import CandidateI.Thin.TraceTest

/-!
# Directions of supported exponents and the trace (Article I, Section 9.10)

For an exponent `a ∈ ℕ^S` write `a'` for `a` without its `p`-entry and `dir a = x(s(a))`, the point
of the simplex in the direction of `a`. This file contains the two facts on the trace at `p ∈ S` with
which the proof of Proposition 9.3 begins:
* `near_trace`: for every open set `U` that contains the trace there is `A₁` such that every
  supported exponent with `log s(a') > A₁ (1 + a_p)` has `dir a' ∈ U`;
* `trace_approx`: every point of the trace is a limit of `dir a'` along supported exponents with
  `log s(a')/(1 + a_p) → ∞`.
The printed proof works with `|a'|` and `a'/|a'|`; here the size is `log s(a')`, which is comparable
with `|a'|`, and no homeomorphism of the simplex is needed.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset Filter Topology
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.TraceTest
open scoped Classical

namespace CandidateI.Trace.Directions
noncomputable section

variable {S : Alphabet}

/-- The point `x(s(a))` of the simplex. -/
def dir (a : S →₀ ℕ) : S → ℝ := Fam.xvec S (Fam.dil S a)

theorem dir_eq_index (a : S →₀ ℕ) : dir a = Fam.xvec S (index S a) := by
  rw [dir, dil_eq_index]

theorem dir_apply (hs : PrimeSet S) (a : S →₀ ℕ) (ℓ : S) :
    dir a ℓ = (a ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) / Lg a := xvec_dil hs a ℓ

theorem dir_mem_Icc (hs : PrimeSet S) (a : S →₀ ℕ) : dir a ∈ Set.Icc (0 : S → ℝ) 1 := by
  constructor
  · intro ℓ
    rw [dir_apply hs]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg' ℓ)) (Lg_nonneg a)
  · intro ℓ
    rw [dir_apply hs]
    exact div_le_one_of_le₀ (term_le_Lg a ℓ) (Lg_nonneg a)

theorem dir_sum (hs : PrimeSet S) {a : S →₀ ℕ} (ha : a ≠ 0) : ∑ ℓ, dir a ℓ = 1 := by
  simp only [dir_apply hs]
  rw [← Finset.sum_div]
  exact div_self (Lg_pos hs ha).ne'

theorem Lg_zero : Lg (0 : S →₀ ℕ) = 0 := by simp [Lg]

theorem ne_zero_of_Lg {a : S →₀ ℕ} (h : 0 < Lg a) : a ≠ 0 := by
  rintro rfl
  rw [Lg_zero] at h
  exact lt_irrefl _ h

/-- `log s(a) = a_p log p + log s(a')`. -/
theorem Lg_split (pS : S) (a : S →₀ ℕ) :
    Lg a = (a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + Lg (a.erase pS) := by
  conv_lhs => rw [← Finsupp.single_add_erase pS a]
  rw [Lg_add, Lg_single]

/-- Adding `x` moves the direction of `y` by at most `log s(x)/log s(y)`. -/
theorem dist_dir_add (hs : PrimeSet S) (x : S →₀ ℕ) {y : S →₀ ℕ} (hy : 0 < Lg y) :
    dist (dir (x + y)) (dir y) ≤ Lg x / Lg y := by
  have hx := Lg_nonneg x
  refine (dist_pi_le_iff (by positivity)).mpr fun ℓ => ?_
  rw [Real.dist_eq, dir_apply hs, dir_apply hs]
  have h := bound_aux (P := Lg x) (Lw := 0) (m := 1) (lam := Lg y) (Λ := Lg x + Lg y)
    (σ := (x ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ)) (α := (y ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ)) (β := 0)
    hx le_rfl hy (by ring) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg' ℓ))
    (term_le_Lg x ℓ) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg' ℓ)) (term_le_Lg y ℓ) le_rfl le_rfl
  have e : ((x + y) ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) / Lg (x + y) =
      ((x ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) + 1 * ((y ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ)) + 0) /
        (Lg x + Lg y) := by
    rw [Lg_add, Finsupp.add_apply, Nat.cast_add]
    ring
  rw [e]
  refine h.trans ?_
  rw [add_zero]
  exact div_le_div_of_nonneg_left hx hy (by linarith)

/-- `x(s(a))` and `x(s(a'))` differ by at most `a_p log p/log s(a')`. -/
theorem dist_dir_erase (hs : PrimeSet S) (pS : S) {a : S →₀ ℕ} (ha : 0 < Lg (a.erase pS)) :
    dist (dir a) (dir (a.erase pS)) ≤
      (a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) / Lg (a.erase pS) := by
  have h := dist_dir_add hs (Finsupp.single pS (a pS)) ha
  rwa [Finsupp.single_add_erase, Lg_single] at h

/-- The exponents with given `p`-entry and bounded `log s(a')` are finite in number. -/
theorem finite_bounded (hs : PrimeSet S) (pS : S) (k : ℕ) (r : ℝ) :
    {b : S →₀ ℕ | b pS = k ∧ Lg (b.erase pS) ≤ r}.Finite := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let M : S →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k + ⌊r / Real.log 2⌋₊
  refine (Set.finite_Icc (0 : S →₀ ℕ) M).subset ?_
  rintro b ⟨hb, hr⟩
  refine ⟨fun ℓ => Nat.zero_le _, fun ℓ => ?_⟩
  change b ℓ ≤ k + ⌊r / Real.log 2⌋₊
  by_cases h : ℓ = pS
  · rw [h, hb]
    exact Nat.le_add_right _ _
  · refine le_add_left (Nat.le_floor ?_)
    rw [le_div_iff₀ l2]
    have h1 := term_le_Lg (b.erase pS) ℓ
    rw [Finsupp.erase_ne h] at h1
    have h2 : Real.log 2 ≤ Real.log ((ℓ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (hs ℓ ℓ.2).two_le)
    calc (b ℓ : ℝ) * Real.log 2 ≤ (b ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ r := h1.trans hr

variable {L : Labels} {I : Type}

/-- **Supported exponents far from the face `x_p > 0` are near the trace.** -/
theorem near_trace (hs : PrimeSet S) (A : I → L → RowRing S) (pS : S) {U : Set (S → ℝ)}
    (hU : IsOpen U) (hT : trace A pS ⊆ U) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ i j a, MvPowerSeries.coeff a (A i j) ≠ 0 →
      A₁ * (1 + a pS) < Lg (a.erase pS) → dir (a.erase pS) ∈ U := by
  by_contra hcon
  push Not at hcon
  choose i j a ha hlt hnot using fun n : ℕ => hcon (n + 1) (by positivity)
  have lp := Fam.prime_pos (fun ℓ h => hs ℓ h) pS
  set lp' := Real.log ((pS : ℕ) : ℝ)
  have ak : ∀ n, (0 : ℝ) ≤ a n pS := fun n => Nat.cast_nonneg _
  have pos : ∀ n, 0 < Lg ((a n).erase pS) := fun n =>
    lt_of_le_of_lt (by have := ak n; positivity) (hlt n)
  obtain ⟨y, -, φ, hφ, lim⟩ := (isCompact_Icc (a := (0 : S → ℝ)) (b := 1)).tendsto_subseq
    (x := fun n => dir ((a n).erase pS)) fun n => dir_mem_Icc hs _
  have hyU : y ∉ U := by
    have := hU.isClosed_compl.mem_of_tendsto lim (Eventually.of_forall fun n => hnot (φ n))
    exact this
  apply hyU
  apply hT
  refine ⟨?_, fun h => ?_⟩
  · -- the points `x(s(a_n))` have the same limit
    have d0 : Tendsto (fun n => dist (dir (a (φ n))) (dir ((a (φ n)).erase pS))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => lp' * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul lp'
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (h1.comp hφ.tendsto_atTop)
      refine (dist_dir_erase hs pS (pos (φ n))).trans ?_
      simp only [Function.comp]
      rw [div_le_iff₀ (pos (φ n))]
      have h2 := (hlt (φ n)).le
      have h3 := ak (φ n)
      have h4 : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
      calc (a (φ n) pS : ℝ) * lp' ≤ lp' * (1 / ((φ n : ℝ) + 1)) *
            (((φ n : ℝ) + 1) * (1 + a (φ n) pS)) := by
            rw [show lp' * (1 / ((φ n : ℝ) + 1)) * (((φ n : ℝ) + 1) * (1 + a (φ n) pS)) =
              lp' * (1 + a (φ n) pS) by field_simp]
            nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have lim' : Tendsto (fun n => dir (a (φ n))) atTop (𝓝 y) := (tendsto_iff_of_dist d0).mpr lim
    have hinf : Tendsto (fun n => Fam.dil S (a (φ n))) atTop atTop := by
      refine (tendsto_natCast_atTop_iff (R := ℝ)).mp (tendsto_atTop_mono (fun n => ?_)
        tendsto_natCast_atTop_atTop)
      refine le_trans ?_ (Real.log_le_self (Nat.cast_nonneg _))
      rw [log_dil hs, Lg_split pS]
      have h2 := (hlt (φ n)).le
      have h3 := ak (φ n)
      have h4 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
      have h5 : 0 ≤ (a (φ n) pS : ℝ) * lp' := mul_nonneg h3 lp.le
      nlinarith
    rw [limitingSupport_eq]
    have cl : MapClusterPt y (atTop ⊓ 𝓟 (listSupport A)) (Fam.xvec S) :=
      MapClusterPt.of_comp (φ := fun n => Fam.dil S (a (φ n))) (p := atTop)
        (tendsto_inf.mpr ⟨hinf, tendsto_principal.mpr (Eventually.of_forall fun n =>
          ⟨i (φ n), j (φ n), a (φ n), ha (φ n), dil_eq_index _⟩)⟩) lim'.mapClusterPt
    exact cl
  · have h1 : Tendsto (fun n => dir ((a (φ n)).erase pS) pS) atTop (𝓝 (y pS)) :=
      ((continuous_apply pS).tendsto y).comp lim
    have h2 : (fun n => dir ((a (φ n)).erase pS) pS) = fun _ => (0 : ℝ) := by
      funext n
      rw [dir_apply hs, Finsupp.erase_same, Nat.cast_zero, zero_mul, zero_div]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **Points of the trace are approached** by `dir a'` along supported exponents with
`log s(a')/(1 + a_p) → ∞`. -/
theorem trace_approx (hs : PrimeSet S) (A : I → L → RowRing S) (pS : S) {z : S → ℝ}
    (hz : z ∈ trace A pS) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ i j a, MvPowerSeries.coeff a (A i j) ≠ 0 ∧ M * (1 + a pS) < Lg (a.erase pS) ∧
      dist (dir (a.erase pS)) z < ε := by
  have lp := Fam.prime_pos (fun ℓ h => hs ℓ h) pS
  set lp' := Real.log ((pS : ℕ) : ℝ) with hlp'
  set M' := max M 1
  have hM' : 1 ≤ M' := le_max_right _ _
  have hM : M ≤ M' := le_max_left _ _
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η ≤ ε ∧ 4 * η ≤ 1 ∧ 8 * M' * η ≤ lp' := by
    refine ⟨min (min (ε / 3) (1 / 4)) (lp' / (8 * M')), by positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min (ε / 3) (1 / 4)) (lp' / (8 * M'))).trans (min_le_left _ _)
      linarith
    · have := (min_le_left (min (ε / 3) (1 / 4)) (lp' / (8 * M'))).trans (min_le_right _ _)
      linarith
    · have := min_le_right (min (ε / 3) (1 / 4)) (lp' / (8 * M'))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  have hz1 := hz.1
  rw [limitingSupport_eq] at hz1
  have freq := mapClusterPt_iff_frequently.mp hz1 (Metric.ball z η) (Metric.ball_mem_nhds z hη)
  have big : ∀ᶠ s : ℕ in atTop ⊓ 𝓟 (listSupport A), lp' / η + 1 ≤ Real.log (s : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _).filter_mono
      inf_le_left
  have mem : ∀ᶠ s : ℕ in atTop ⊓ 𝓟 (listSupport A), s ∈ listSupport A :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨s, hball, hbig, i, j, a, ha, rfl⟩ := (freq.and_eventually (big.and mem)).exists
  refine ⟨i, j, a, ha, ?_⟩
  rw [← dil_eq_index, log_dil hs] at hbig
  rw [← dir_eq_index, Metric.mem_ball] at hball
  have ak : (0 : ℝ) ≤ a pS := Nat.cast_nonneg _
  set Λ := Lg a with hΛ
  have hΛη : lp' < η * Λ := by
    have : lp' / η < Λ := by linarith
    rw [div_lt_iff₀ hη] at this
    linarith
  have hΛ0 : 0 < Λ := by
    by_contra h
    have := mul_nonneg hη.le (neg_nonneg.mpr (not_lt.mp h))
    linarith
  -- the `p`-coordinate is small
  have hp : (a pS : ℝ) * lp' < η * Λ := by
    have h4 : |dir a pS - z pS| < η := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ pS).trans_lt hball
    rw [hz.2 pS.2, sub_zero, dir_apply hs] at h4
    have h5 := (le_abs_self _).trans_lt h4
    rwa [div_lt_iff₀ hΛ0] at h5
  have split := Lg_split pS a
  have hL : 3 / 4 * Λ ≤ Lg (a.erase pS) := by
    have : η * Λ ≤ 1 / 4 * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ0.le
    linarith
  have hL0 : 0 < Lg (a.erase pS) := by linarith
  constructor
  · have h4 : lp' * (M' * (1 + a pS)) < lp' * (1 / 4 * Λ) := by
      calc lp' * (M' * (1 + a pS)) = M' * (lp' + a pS * lp') := by ring
        _ < M' * (η * Λ + η * Λ) := by
            refine mul_lt_mul_of_pos_left (by linarith) (by linarith)
        _ = (8 * M' * η) * (1 / 4 * Λ) := by ring
        _ ≤ lp' * (1 / 4 * Λ) := mul_le_mul_of_nonneg_right h3 (by linarith)
    have h5 := lt_of_mul_lt_mul_left h4 lp.le
    have h6 : M * (1 + a pS) ≤ M' * (1 + a pS) := mul_le_mul_of_nonneg_right hM (by linarith)
    linarith
  · have h4 := dist_dir_erase hs pS hL0
    have h5 : (a pS : ℝ) * lp' / Lg (a.erase pS) ≤ 2 * η := by
      rw [div_le_iff₀ hL0]
      nlinarith
    calc dist (dir (a.erase pS)) z ≤ dist (dir (a.erase pS)) (dir a) + dist (dir a) z :=
          dist_triangle _ _ _
      _ < 2 * η + η := by
          rw [dist_comm]
          exact add_lt_add_of_le_of_lt (h4.trans h5) hball
      _ ≤ ε := by linarith

end
end CandidateI.Trace.Directions
