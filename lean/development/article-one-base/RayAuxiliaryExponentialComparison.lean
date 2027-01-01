import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Scale control and the final comparison of the two bounds.
The Taylor slope is fixed before the auxiliary degrees. -/
namespace ArticleI.Manuscript

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

theorem raySchedule_exponentialUpper {I : Type} [Fintype I] (q : I → ℕ)
    (hq : ∀ i, 2 ≤ q i) (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) :
    ∃ B : ℝ, 0 < B ∧ ∃ T : ℕ → ℕ, ∀ t,
      (∀ i, q i ^ k i t ≤ T t) ∧ (T t : ℝ) ≤ B * Real.exp t := by
  classical
  let Q := Finset.univ.sup q
  let B : ℝ := 1 + (Q : ℝ)^E
  let T (t : ℕ) := Finset.univ.sup (fun i => q i ^ k i t)
  have nonneg : 0 ≤ (Q : ℝ)^E := by positivity
  refine ⟨B, by dsimp [B]; linarith, T, fun t => ⟨fun i => Finset.le_sup (f := fun i => q i ^ k i t) (Finset.mem_univ i), ?_⟩⟩
  have candidate (i : I) : (q i : ℝ)^k i t ≤ B * Real.exp t := by
    have qpos : (0 : ℝ) < q i := by exact_mod_cast (show 0 < q i by have := hq i; omega)
    have one : (1 : ℝ) < q i := by exact_mod_cast (show 1 < q i by have := hq i; omega)
    have logpos := Real.log_pos one
    have upper : (k i t : ℝ) * Real.log (q i : ℝ) ≤ t + E * Real.log (q i : ℝ) := by
      have := (le_div_iff₀ logpos).mp (show (k i t : ℝ) - E ≤ t / Real.log (q i : ℝ) by
        have h := (abs_le.mp (error t i)).2
        linarith)
      rw [sub_mul] at this
      linarith
    have leQ : (q i : ℝ) ≤ Q := by exact_mod_cast (Finset.le_sup (f := q) (Finset.mem_univ i))
    have power (j : ℕ) : Real.exp ((j : ℝ) * Real.log (q i : ℝ)) = (q i : ℝ)^j := by
      rw [← Real.log_pow, Real.exp_log (pow_pos qpos _)]
    calc
      _ = Real.exp ((k i t : ℝ) * Real.log (q i : ℝ)) := (power _).symm
      _ ≤ Real.exp (t + E * Real.log (q i : ℝ)) := Real.exp_le_exp.mpr upper
      _ = (q i : ℝ)^E * Real.exp t := by rw [Real.exp_add, power, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ qpos.le leQ E).trans (by dsimp [B]; linarith)) (Real.exp_pos _).le
  have nbound : T t ≤ ⌊B * Real.exp t⌋₊ := by
    apply Finset.sup_le
    intro i _
    exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast candidate i)
  exact (by exact_mod_cast nbound : (T t : ℝ) ≤ ⌊B * Real.exp t⌋₊).trans
    (Nat.floor_le (by positivity))

theorem rayAuxiliary_chooseSlope {lower gain : ℝ} (hg : 0 < gain) :
    ∃ a : ℕ, 0 < a ∧ ∀ H : ℕ, 0 < H → lower * H < gain * (a*H : ℕ) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max 0 (lower/gain))
  have apos : 0 < a := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left 0 (lower/gain)) ha)
  have slope := (div_lt_iff₀ hg).mp ((le_max_right 0 (lower/gain)).trans_lt ha)
  refine ⟨a, apos, fun H hH => ?_⟩
  rw [Nat.cast_mul, ← mul_assoc, mul_comm gain]
  exact mul_lt_mul_of_pos_right slope (by exact_mod_cast hH)

theorem rayAuxiliary_exponentialContradiction {W : Set ℕ} (f : ℕ → ℂ)
    {A B slope growth : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {lower upper : ℝ} (strict : lower < upper)
    (frequent : ∀ N : ℕ, ∃ t ≥ N, t ∈ W ∧ f t ≠ 0)
    (height : ∀ᶠ t : ℕ in atTop, t ∈ W → f t ≠ 0 →
      1 / (A * Real.exp (lower * Real.exp t)) ≤ ‖f t‖)
    (analytic : ∀ᶠ t : ℕ in atTop, t ∈ W →
      ‖f t‖ ≤ B * Real.exp (growth * (t + 1) + slope - upper * Real.exp t)) :
    False := by
  let ε := (upper-lower)/2
  have pos : 0 < ε := by dsimp [ε]; linarith
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have lim1 : Tendsto (fun t : ℕ => (t : ℝ) * Real.exp (-(t : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp cast
  have lim0 : Tendsto (fun t : ℕ => Real.exp (-(t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp cast
  have aff : Tendsto (fun t : ℕ => (growth * ((t : ℝ) + 1) + slope) * Real.exp (-(t : ℝ)))
      atTop (𝓝 0) := by
    convert (lim1.const_mul growth).add (lim0.const_mul (growth+slope)) using 1
    · ext t
      ring
    · ring_nf
  have affine : ∀ᶠ t : ℕ in atTop, growth * ((t : ℝ)+1) + slope < ε * Real.exp t := by
    filter_upwards [(tendsto_order.1 aff).2 ε pos] with t ht
    have h := mul_lt_mul_of_pos_right ht (Real.exp_pos (t : ℝ))
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  have decay : Tendsto (fun t : ℕ => A * B * Real.exp (-(ε * Real.exp t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((Real.tendsto_exp_atTop.comp cast).const_mul_atTop pos)).const_mul (A*B)
  obtain ⟨N, above⟩ := eventually_atTop.1
    (height.and (analytic.and (affine.and ((tendsto_order.1 decay).2 1 zero_lt_one))))
  obtain ⟨t, htN, ht, nz⟩ := frequent N
  obtain ⟨l, u, a, endBound⟩ := above t htN
  have start := (div_le_iff₀ (mul_pos hA (Real.exp_pos _))).mp ((l ht nz).trans (u ht))
  have expBound : growth * ((t : ℝ)+1) + slope - upper * Real.exp t + lower * Real.exp t
      ≤ -(ε * Real.exp t) := by
    dsimp [ε] at a ⊢
    linarith
  have next : (B * Real.exp (growth * ((t : ℝ)+1) + slope - upper * Real.exp t)) *
      (A * Real.exp (lower * Real.exp t)) ≤ A * B * Real.exp (-(ε * Real.exp t)) := by
    calc
      _ = A * B * Real.exp
        (growth * ((t : ℝ)+1) + slope - upper * Real.exp t + lower * Real.exp t) := by
          rw [Real.exp_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expBound) (mul_nonneg hA.le hB)
  exact (start.trans next).not_gt endBound

end ArticleI.Manuscript
