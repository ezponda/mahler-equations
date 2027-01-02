import Exact.Sparse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Article I, Section 1, "What remains open": the support `{2^a 3^c}`

The elementary facts on the support of the opening example `G` that the article uses to compare with two criteria of the literature.

* `coefficient`, `mem_support_iff`: the coefficient of `G` at `2^a 3^c` is `binom(a+c, a)`, and the support is `{2^a 3^c}`.
* `power_of_two_between`: the support meets every `[R, 2R)`, `R ≥ 1`, by powers of two.
* `count`: it has `O((1 + log R)²)` elements up to `R`.
* `binomial_bound`: `binom(a+c, a) ≤ 2^(a+c) ≤ 2^a 3^c`.
* `gaps_tend_to_zero`: the gaps on the logarithmic scale tend to zero.

The two cited criteria are not stated here. No external input is used.
-/

set_option autoImplicit false

open ArticleI

namespace CandidateI.Text.SmoothSupport
noncomputable section

/-- The integers `2^a 3^c`. -/
def support : Set ℕ := {n | ∃ a c : ℕ, n = 2 ^ a * 3 ^ c}

/-- The coefficient of `G` at `2^a 3^c` is `binom(a+c, a)`. Uses: none. -/
theorem coefficient {G : Series} (h : Pascal G) : ∀ a c : ℕ, PowerSeries.coeff (2 ^ a * 3 ^ c) G = ((a + c).choose a : K)
  | 0, c => by rw [pow_zero, one_mul, pascalAtThree h, Nat.choose_zero_right, Nat.cast_one]
  | a + 1, 0 => by
    have n1 : ¬ 2 ^ (a + 1) * 3 ^ 0 = 1 := by rw [pow_zero, mul_one]; exact (Nat.one_lt_two_pow (Nat.succ_ne_zero a)).ne'
    have d2 : 2 ∣ 2 ^ (a + 1) * 3 ^ 0 := ⟨2 ^ a, by ring⟩
    have d3 : ¬ 3 ∣ 2 ^ (a + 1) * 3 ^ 0 := by
      rw [pow_zero, mul_one]
      exact fun d => absurd (Nat.prime_three.dvd_of_dvd_pow d) (by decide)
    have q : 2 ^ (a + 1) * 3 ^ 0 / 2 = 2 ^ a * 3 ^ 0 := Nat.div_eq_of_eq_mul_right two_pos (by ring)
    rw [pascalCoeffEq h, ite_eq_right n1, ite_eq_left d2, ite_eq_right d3, q, coefficient h a 0]
    simp
  | a + 1, c + 1 => by
    have n1 : ¬ 2 ^ (a + 1) * 3 ^ (c + 1) = 1 := by
      have : 2 * 1 ≤ 2 ^ (a + 1) * 3 ^ (c + 1) := Nat.mul_le_mul (Nat.one_lt_two_pow (Nat.succ_ne_zero a)) (Nat.one_le_pow (c + 1) 3 three_pos)
      omega
    have d2 : 2 ∣ 2 ^ (a + 1) * 3 ^ (c + 1) := ⟨2 ^ a * 3 ^ (c + 1), by ring⟩
    have d3 : 3 ∣ 2 ^ (a + 1) * 3 ^ (c + 1) := ⟨2 ^ (a + 1) * 3 ^ c, by ring⟩
    have q2 : 2 ^ (a + 1) * 3 ^ (c + 1) / 2 = 2 ^ a * 3 ^ (c + 1) := Nat.div_eq_of_eq_mul_right two_pos (by ring)
    have q3 : 2 ^ (a + 1) * 3 ^ (c + 1) / 3 = 2 ^ (a + 1) * 3 ^ c := Nat.div_eq_of_eq_mul_right three_pos (by ring)
    rw [pascalCoeffEq h, ite_eq_right n1, ite_eq_left d2, ite_eq_left d3, q2, q3, coefficient h a (c + 1), coefficient h (a + 1) c, zero_add, ← Nat.cast_add]
    congr 1
    rw [show a + 1 + (c + 1) = a + (c + 1) + 1 by ring, Nat.choose_succ_succ, show a + 1 + c = a + (c + 1) by ring]
  termination_by a c => a + c

/-- The support of the opening example `G` is `{2^a 3^c}`. Uses: none. -/
theorem mem_support_iff {G : Series} (h : Pascal G) (n : ℕ) : PowerSeries.coeff n G ≠ 0 ↔ n ∈ support := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ne
      have n0 : n ≠ 0 := by
        rintro rfl
        exact ne (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h.1)
      by_cases n1 : n = 1
      · exact ⟨0, 0, n1⟩
      rw [pascalCoeffEq h, ite_eq_right n1, zero_add] at ne
      rcases not_and_or.mp (fun u : (if 2 ∣ n then PowerSeries.coeff (n / 2) G else 0) = 0 ∧ (if 3 ∣ n then PowerSeries.coeff (n / 3) G else 0) = 0 =>
        ne (by rw [u.1, u.2, add_zero])) with u | u
      · obtain ⟨d, v⟩ := ite_ne_right_iff.mp u
        obtain ⟨a, c, e⟩ := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero n0) one_lt_two) v
        exact ⟨a + 1, c, by rw [← Nat.mul_div_cancel' d, e]; ring⟩
      · obtain ⟨d, v⟩ := ite_ne_right_iff.mp u
        obtain ⟨a, c, e⟩ := ih (n / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero n0) (by norm_num)) v
        exact ⟨a, c + 1, by rw [← Nat.mul_div_cancel' d, e]; ring⟩
  · rintro ⟨a, c, rfl⟩
    rw [coefficient h]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right a c)).ne'

/-- **Section 1, "What remains open"**: "the support meets every `[R, 2R)` for `R ≥ 1` by powers of two". Uses: none. -/
theorem power_of_two_between {R : ℝ} (hR : 1 ≤ R) : ∃ a : ℕ, 2 ^ a ∈ support ∧ R ≤ ((2 ^ a : ℕ) : ℝ) ∧ ((2 ^ a : ℕ) : ℝ) < 2 * R := by
  obtain ⟨n, le, lt⟩ := exists_nat_pow_near hR one_lt_two
  rcases le.eq_or_lt with e | e
  · exact ⟨n, ⟨n, 0, by simp⟩, by push_cast; exact e.ge, by push_cast; linarith⟩
  · exact ⟨n + 1, ⟨n + 1, 0, by simp⟩, by push_cast; exact lt.le, by push_cast; rw [pow_succ]; linarith⟩

/-- **Section 1, "What remains open"**: the support "has `O((1 + log R)²)` elements up to `R`"; the constant `4` is enough. Uses: none. -/
theorem count {R : ℝ} (hR : 1 ≤ R) :
    {n ∈ support | (n : ℝ) ≤ R}.Finite ∧ ({n ∈ support | (n : ℝ) ≤ R}.ncard : ℝ) ≤ 4 * (1 + Real.log R) ^ 2 := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have half : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lR : 0 ≤ Real.log R := Real.log_nonneg hR
  let M := ⌊Real.log R / Real.log 2⌋₊
  let T := ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).image fun x : ℕ × ℕ => 2 ^ x.1 * 3 ^ x.2
  have sub : {n ∈ support | (n : ℝ) ≤ R} ⊆ (T : Set ℕ) := by
    rintro n ⟨⟨a, c, rfl⟩, le⟩
    have small {e : ℕ} (h : 2 ^ e ≤ 2 ^ a * 3 ^ c) : e < M + 1 := by
      refine Nat.lt_succ_of_le (Nat.le_floor ?_)
      rw [le_div_iff₀ l2, ← Real.log_pow]
      refine Real.log_le_log (by positivity) (le_trans ?_ le)
      exact_mod_cast h
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (small ?_), Finset.mem_range.mpr (small ?_)⟩, rfl⟩)
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    · exact (Nat.pow_le_pow_left (by norm_num) c).trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨T.finite_toSet.subset sub, ?_⟩
  have card : {n ∈ support | (n : ℝ) ≤ R}.ncard ≤ (M + 1) * (M + 1) := by
    refine (Set.ncard_le_ncard sub T.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])
  have hM : (M : ℝ) + 1 ≤ 2 * (1 + Real.log R) := by
    have f : (M : ℝ) ≤ Real.log R / Real.log 2 := Nat.floor_le (div_nonneg lR l2.le)
    have g : Real.log R / Real.log 2 ≤ 2 * Real.log R := by
      rw [div_le_iff₀ l2]
      nlinarith [mul_nonneg lR (sub_nonneg.mpr half.le)]
    linarith
  calc ({n ∈ support | (n : ℝ) ≤ R}.ncard : ℝ) ≤ ((M : ℝ) + 1) * (M + 1) := by exact_mod_cast card
    _ ≤ (2 * (1 + Real.log R)) * (2 * (1 + Real.log R)) := mul_le_mul hM hM (by positivity) (by linarith)
    _ = 4 * (1 + Real.log R) ^ 2 := by ring

/-- **Section 1, "What remains open"**: "`binom(a+c, a) ≤ 2^(a+c) ≤ 2^a 3^c`". Uses: none. -/
theorem binomial_bound (a c : ℕ) : (a + c).choose a ≤ 2 ^ (a + c) ∧ 2 ^ (a + c) ≤ 2 ^ a * 3 ^ c := by
  refine ⟨Nat.choose_le_two_pow _ _, ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) c)

theorem log_ratio_irrational : Irrational (Real.log 2 / Real.log 3) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨q, hq⟩
  have pos : 0 < q := by
    have : (0 : ℝ) < q := by
      rw [hq]
      exact div_pos l2 l3
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr pos).le
  have e : (q.den : ℝ) * Real.log 2 = p * Real.log 3 := by
    have v : (q : ℝ) = (p : ℝ) / q.den := by
      rw [Rat.cast_def, hp]
      simp
    rw [v, div_eq_div_iff (by exact_mod_cast q.den_ne_zero) l3.ne'] at hq
    linarith
  rw [← Real.log_pow, ← Real.log_pow] at e
  have f : (2 : ℕ) ^ q.den = 3 ^ p := by
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) e
  exact oddThree p (f ▸ dvd_pow_self 2 q.den_ne_zero)

/-- **Section 1, "What remains open"**: "the gaps on the logarithmic scale tend to zero": for every `ε > 0`, each interval `[r, r + ε)` with `r` large contains the logarithm of an element of the support.
Uses: none. -/
theorem gaps_tend_to_zero {ε : ℝ} (hε : 0 < ε) : ∃ r₀ : ℝ, ∀ r ≥ r₀, ∃ n ∈ support, r ≤ Real.log n ∧ Real.log n < r + ε := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- a combination `u = x log 2 + y log 3` in `(0, ε)`
  obtain ⟨u, hu, u0, uε⟩ := (dense_addSubgroupClosure_pair_iff.mpr log_ratio_irrational).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hε)
  obtain ⟨x, y, rfl⟩ := AddSubgroup.mem_closure_pair.mp hu
  simp only [zsmul_eq_mul] at u0 uε
  set u := (x : ℝ) * Real.log 2 + y * Real.log 3 with hdef
  let N := ⌈Real.log 2 / u⌉₊
  refine ⟨(N * x.natAbs : ℕ) * Real.log 2 + (N * y.natAbs : ℕ) * Real.log 3, fun r hr => ?_⟩
  set w := ((N * x.natAbs : ℕ) : ℝ) * Real.log 2 + (N * y.natAbs : ℕ) * Real.log 3 with hw
  -- `r = w + k log 2 + s` with `0 ≤ s < log 2`, and `j = ⌈s/u⌉ ≤ N`
  let k := ⌊(r - w) / Real.log 2⌋₊
  have k1 : (k : ℝ) * Real.log 2 ≤ r - w := (le_div_iff₀ l2).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hr) l2.le))
  have k2 : r - w < (k + 1) * Real.log 2 := (div_lt_iff₀ l2).mp (Nat.lt_floor_add_one _)
  set s := r - w - k * Real.log 2 with hs
  let j := ⌈s / u⌉₊
  have s0 : 0 ≤ s := by linarith
  have s1 : s ≤ Real.log 2 := by linarith
  have jN : j ≤ N := Nat.ceil_mono (div_le_div_of_nonneg_right s1 u0.le)
  have j1 : s ≤ j * u := (div_le_iff₀ u0).mp (Nat.le_ceil _)
  have j2 : (j : ℝ) * u < s + u := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg s0 u0.le)) u0
    rw [add_mul, div_mul_cancel₀ _ u0.ne', one_mul] at h
    exact h
  have nonneg (z : ℤ) : ∃ m : ℕ, (m : ℝ) = (N * z.natAbs : ℕ) + j * z := by
    have h : 0 ≤ ((N * z.natAbs : ℕ) : ℤ) + j * z := by
      have jN' : (j : ℤ) ≤ N := by exact_mod_cast jN
      have a := mul_le_mul_of_nonneg_right jN' (abs_nonneg z)
      have b := mul_le_mul_of_nonneg_left (neg_abs_le z) (Int.natCast_nonneg j)
      rw [Nat.cast_mul, Int.natCast_natAbs]
      linarith
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨m, ?_⟩
    have c := congrArg (Int.cast : ℤ → ℝ) hm
    push_cast [Nat.cast_natAbs] at c ⊢
    linarith
  obtain ⟨A, hA⟩ := nonneg x
  obtain ⟨C, hC⟩ := nonneg y
  have value : Real.log ((2 ^ (A + k) * 3 ^ C : ℕ) : ℝ) = w + k * Real.log 2 + j * u := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_add, hA, hC, hw, hdef]
    ring
  refine ⟨2 ^ (A + k) * 3 ^ C, ⟨_, _, rfl⟩, ?_, ?_⟩ <;> rw [value] <;> linarith

end
end CandidateI.Text.SmoothSupport
