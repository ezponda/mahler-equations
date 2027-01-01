import CandidateI.Orbits.SmallWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 17.2 (`bandfailure`): the paragraph after the proof

Article I, Section 17 (`question.tex`, the sentences after the proof of Proposition 17.2, and in the proof
"leave arbitrarily large empty bands in (bandcondition) for every fixed `B`" and "ruling out a nontrivial
weight combination of finite support"). The statements are about the weights
`CandidateI.Orbits.SmallWeights.weights b` of `CandidateI.Orbits.SmallWeights.bandfailure`; `bandfailure_weights`
joins them with the proposition.

* `empty_band`: for every `B` there are arbitrarily large `T` with all three weights zero on
  `T ≤ log s ≤ T^B`;
* `band_condition_fails`: hence (bandcondition) fails for every `B`;
* `long_gap`: arbitrarily long gaps on the dyadic ray;
* `infinitely_often`: each weight is nonzero infinitely often on the dyadic ray;
* `no_recurrence`: none satisfies an eventual linear recurrence on the dyadic ray;
* `independent_mod_finite`: no nontrivial combination over `K` has finite support.
-/

set_option autoImplicit false

open ArticleI Finset Filter Topology I4Contacto
open CandidateI.Orbits CandidateI.Orbits.SparseNumbers CandidateI.Orbits.SmallWeights
open scoped Classical

noncomputable section
namespace CandidateI.Printed.SparseBands

variable {b : ℕ}

theorem exists_step {i : Fin 3} {s : ℕ} (h : weights b i s ≠ 0) : ∃ k, 2 ^ exp b k = s := by
  by_contra no
  exact h (weights_of_not b i no)

theorem exists_exponent {i : Fin 3} {e : ℕ} (h : weights b i (2 ^ e) ≠ 0) : ∃ k, exp b k = e := by
  obtain ⟨k, hk⟩ := exists_step h
  exact ⟨k, Nat.pow_right_injective le_rfl hk⟩

theorem zero_between {i : Fin 3} {j e : ℕ} (lo : exp b j < e) (hi : e < exp b (j + 1)) :
    weights b i (2 ^ e) = 0 := by
  by_contra h
  obtain ⟨k, rfl⟩ := exists_exponent h
  have h1 := (exp_strictMono b).lt_iff_lt.mp lo
  have h2 := (exp_strictMono b).lt_iff_lt.mp hi
  omega

/-- The exponents grow faster than the exponential function. -/
theorem exp_large (hb : 2 ≤ b) (j : ℕ) : 2 * 2 ^ exp b j ≤ exp b (j + 1) := by
  have large : 2 ^ exp b j ≤ mod b j := by
    have h1 : 2 ^ exp b j < 2 ^ 2 ^ exp b j := Nat.lt_two_pow_self
    have h2 : 2 ^ 2 ^ exp b j ≤ b ^ 2 ^ exp b j := Nat.pow_le_pow_left hb _
    rw [mod]
    omega
  have h : 2 ^ exp b j ≤ den b (j + 2) := by
    rw [den_step]
    exact large.trans (Nat.le_mul_of_pos_left _ (den_pos hb j))
  rw [exp_step]
  omega

theorem even_step (j : ℕ) (h : j % 2 = 0) :
    weights b 0 (2 ^ exp b j) = den b (j + 1) ∧ weights b 1 (2 ^ exp b j) = 0 := by
  constructor
  · rw [weights_apply]
    change weight b 0 j = _
    simp [weight, h]
  · rw [weights_apply]
    change weight b 1 j = _
    simp [weight, h]

theorem odd_step (j : ℕ) (h : j % 2 = 1) :
    weights b 0 (2 ^ exp b j) = 0 ∧ weights b 1 (2 ^ exp b j) = den b (j + 1) := by
  constructor
  · rw [weights_apply]
    change weight b 0 j = _
    simp [weight, h]
  · rw [weights_apply]
    change weight b 1 j = _
    simp [weight, h]

theorem third (j : ℕ) : weights b 2 (2 ^ exp b j) = num b (j + 1) := weights_apply b 2 j

theorem num_pos (hb : 2 ≤ b) (j : ℕ) : 0 < num b (j + 2) := by
  rw [num_step]
  exact Nat.add_pos_right _ (Nat.mul_pos (den_pos hb _) (den_pos hb _))

/-- Every weight is nonzero at arbitrarily late steps. -/
theorem late_step (hb : 2 ≤ b) (i : Fin 3) (n : ℕ) : ∃ j, n ≤ j ∧ weights b i (2 ^ exp b j) ≠ 0 := by
  fin_cases i
  · refine ⟨2 * n, by omega, ?_⟩
    change weights b 0 _ ≠ 0
    rw [(even_step (2 * n) (by omega)).1]
    exact (den_pos hb _).ne'
  · refine ⟨2 * n + 1, by omega, ?_⟩
    change weights b 1 _ ≠ 0
    rw [(odd_step (2 * n + 1) (by omega)).2]
    exact (den_pos hb _).ne'
  · refine ⟨n + 1, by omega, ?_⟩
    change weights b 2 _ ≠ 0
    rw [third]
    exact (num_pos hb n).ne'

/-- "Each is nonzero infinitely often", on the dyadic ray. Uses: none. -/
theorem infinitely_often (hb : 2 ≤ b) (i : Fin 3) : {e : ℕ | weights b i (2 ^ e) ≠ 0}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨j, hj, h⟩ := late_step hb i n
  exact ⟨exp b j, h, by have := le_exp b j; omega⟩

/-- "Arbitrarily long gaps on the dyadic ray": for all `ℓ`, `m₀` the three weights vanish at
`2^m, …, 2^(m+ℓ)` for some `m ≥ m₀`. Uses: none. -/
theorem long_gap (hb : 2 ≤ b) (ℓ m₀ : ℕ) :
    ∃ m, m₀ ≤ m ∧ ∀ e, m ≤ e → e ≤ m + ℓ → ∀ i, weights b i (2 ^ e) = 0 := by
  have h1 := le_exp b (m₀ + ℓ)
  have h2 := exp_large hb (m₀ + ℓ)
  have h3 : exp b (m₀ + ℓ) < 2 ^ exp b (m₀ + ℓ) := Nat.lt_two_pow_self
  exact ⟨exp b (m₀ + ℓ) + 1, by omega, fun e lo hi i => zero_between (j := m₀ + ℓ) (by omega) (by omega)⟩

/-- "None satisfies an eventual linear recurrence", with coefficients in `K`. Uses: none. -/
theorem no_recurrence (hb : 2 ≤ b) (i : Fin 3) :
    ¬ ∃ (r : ℕ) (c : Fin r → K) (e₀ : ℕ), ∀ e, e₀ ≤ e →
      (weights b i (2 ^ (e + r)) : K) = ∑ j : Fin r, c j * (weights b i (2 ^ (e + j.val)) : K) := by
  rintro ⟨r, c, e₀, rec⟩
  obtain ⟨m, hm, gap⟩ := long_gap hb r e₀
  have zero : ∀ e, m ≤ e → weights b i (2 ^ e) = 0 := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro he
      by_cases h : e ≤ m + r
      · exact gap e he h i
      · obtain ⟨d, rfl⟩ : ∃ d, e = d + r := ⟨e - r, by omega⟩
        have h := rec d (by omega)
        rw [Finset.sum_eq_zero fun j _ => by
          rw [ih (d + j.val) (by have := j.2; omega) (by omega), Nat.cast_zero, mul_zero]] at h
        exact_mod_cast h
  obtain ⟨j, hj, h⟩ := late_step hb i m
  exact h (zero _ (by have := le_exp b j; omega))

/-- The bands of (bandcondition) are empty for arbitrarily large `T`, for every `B`. Uses: none. -/
theorem empty_band (hb : 2 ≤ b) (B T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∀ s : ℕ, T ≤ Real.log s → Real.log s ≤ T ^ B →
      ∀ i, weights b i s = 0 := by
  have log2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have grow : Tendsto (fun j => (exp b j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (exp_strictMono b).tendsto_atTop
  have small := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero B (Real.log 2) log2).comp grow
  obtain ⟨j, hT, hs⟩ := ((grow.eventually_ge_atTop T₀).and
    (small.eventually (gt_mem_nhds zero_lt_one))).exists
  change (exp b j : ℝ) ^ B * Real.exp (-Real.log 2 * exp b j) < 1 at hs
  have pos : (0 : ℝ) < exp b j := by
    have := le_exp b j
    exact_mod_cast (by omega : 0 < exp b j)
  have power : (exp b j : ℝ) ^ B < 2 ^ exp b j := by
    have e : (2 : ℝ) ^ exp b j = Real.exp (Real.log 2 * exp b j) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _), ← e] at hs
    exact hs
  refine ⟨exp b j, hT, pos, fun s lo hi i => ?_⟩
  by_contra h
  obtain ⟨k, rfl⟩ := exists_step h
  have e : Real.log ((2 ^ exp b k : ℕ) : ℝ) = exp b k * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  rw [e] at lo hi
  have half : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have one : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have later : exp b j < exp b k := by
    have kpos : (0 : ℝ) < exp b k := by
      have := le_exp b k
      exact_mod_cast (by omega : 0 < exp b k)
    have : (exp b j : ℝ) < exp b k := lo.trans_lt (by nlinarith)
    exact_mod_cast this
  have next : exp b (j + 1) ≤ exp b k :=
    (exp_strictMono b).monotone ((exp_strictMono b).lt_iff_lt.mp later)
  have big : (2 : ℝ) * 2 ^ exp b j ≤ exp b k := by exact_mod_cast (exp_large hb j).trans next
  have p : (0 : ℝ) < 2 ^ exp b j := by positivity
  nlinarith

/-- (bandcondition) fails for every `B`: the rows `(ω_i(s))` with `T ≤ log s ≤ T^B` do not span `ℚ³` for
every sufficiently large `T`. Here `s` runs over all positive integers, not only over the powers of two.
Uses: none. -/
theorem band_condition_fails (hb : 2 ≤ b) (B : ℝ) :
    ¬ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → Submodule.span ℚ {row : Fin 3 → ℚ | ∃ s : ℕ,
      T ≤ Real.log s ∧ Real.log s ≤ T ^ B ∧ row = fun i => (weights b i s : ℚ)} = ⊤ := by
  rintro ⟨T₀, h⟩
  obtain ⟨T, hT, -, zero⟩ := empty_band hb B T₀
  have bot : Submodule.span ℚ {row : Fin 3 → ℚ | ∃ s : ℕ,
      T ≤ Real.log s ∧ Real.log s ≤ T ^ B ∧ row = fun i => (weights b i s : ℚ)} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨s, lo, hi, rfl⟩
    funext i
    rw [zero s lo hi i, Nat.cast_zero, Pi.zero_apply]
  exact bot_ne_top (bot.symm.trans (h T hT))

/-- The weights are linearly independent over `K` modulo functions of finite support. Uses: none. -/
theorem independent_mod_finite (hb : 2 ≤ b) (c : Fin 3 → K)
    (fin : {s : ℕ | ∑ i, c i * (weights b i s : K) ≠ 0}.Finite) : c = 0 := by
  obtain ⟨M, hM⟩ := fin.bddAbove
  have zero (j : ℕ) (hj : M ≤ j) : c 0 * (weights b 0 (2 ^ exp b j) : K) +
      c 1 * (weights b 1 (2 ^ exp b j) : K) + c 2 * (weights b 2 (2 ^ exp b j) : K) = 0 := by
    rw [← Fin.sum_univ_three fun i => c i * (weights b i (2 ^ exp b j) : K)]
    by_contra h
    have h1 := hM (show 2 ^ exp b j ∈ _ from h)
    have h2 : exp b j < 2 ^ exp b j := Nat.lt_two_pow_self
    have h3 := le_exp b j
    omega
  have ne (j : ℕ) : (den b j : K) ≠ 0 := Nat.cast_ne_zero.mpr (den_pos hb j).ne'
  have even (j : ℕ) (hj : M ≤ j) (h : j % 2 = 0) :
      c 0 * (den b (j + 1) : K) + c 2 * (num b (j + 1) : K) = 0 := by
    have z := zero j hj
    rw [(even_step j h).1, (even_step j h).2, third, Nat.cast_zero, mul_zero, add_zero] at z
    exact z
  have c2 : c 2 = 0 := by
    have h1 := even (2 * M) (by omega) (by omega)
    have h2 := even (2 * M + 2) (by omega) (by omega)
    rw [show 2 * M + 2 + 1 = 2 * M + 1 + 2 from rfl, den_step, num_step] at h2
    push_cast at h2
    have h3 : c 2 * ((den b (2 * M + 1) : K) * den b (2 * M + 1 + 1)) = 0 := by
      linear_combination h2 - (mod b (2 * M + 1) : K) * h1
    exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero (ne _) (ne _))
  have c0 : c 0 = 0 := by
    have h1 := even (2 * M) (by omega) (by omega)
    rw [c2, zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (ne _)
  have c1 : c 1 = 0 := by
    have z := zero (2 * M + 1) (by omega)
    rw [(odd_step (2 * M + 1) (by omega)).2, c2, c0, zero_mul, zero_mul, add_zero, zero_add] at z
    exact (mul_eq_zero.mp z).resolve_right (ne _)
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2

/-- **Proposition 17.2 (`bandfailure`) with the sentences that follow it.** For every integer `b ≥ 2` the
weights `ω = weights b` on powers of two, `ω_i(s) ≤ log(s + 2)`, have the properties of the proposition
(independent functions, values `x, y, xy` at `1/b`), and also: (bandcondition) fails for every `B`; the three
weights have arbitrarily long common gaps on the dyadic ray; each is nonzero infinitely often on it; none
satisfies an eventual linear recurrence there; and they are linearly independent modulo functions of finite
support. Uses: none. -/
theorem bandfailure_weights (b : ℕ) (hb : 2 ≤ b) :
    ∃ ω : Fin 3 → ℕ → ℕ, (∀ i s, ω i s ≠ 0 → ∃ e, s = 2 ^ e) ∧
      (∀ i s, (ω i s : ℝ) ≤ Real.log (s + 2)) ∧
      (letI : Algebra (FractionRing (Polynomial K)) (LaurentSeries K) :=
          I4Base.CoeffExtension.rationalLaurent.toAlgebra;
        AlgebraicIndependent (FractionRing (Polynomial K)) fun i =>
          HahnSeries.ofPowerSeries ℤ K (Dyadic.lambert fun s => (ω i s : K))) ∧
      (∃ x y : ℂ, (∀ i, Absolute embed (embed (b : K)⁻¹) (Dyadic.lambert fun s => (ω i s : K))
          (![x, y, x * y] i)) ∧ AlgebraicIndependent K ![x, y]) ∧
      (∀ B : ℝ, ¬ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → Submodule.span ℚ {row : Fin 3 → ℚ | ∃ s : ℕ,
        T ≤ Real.log s ∧ Real.log s ≤ T ^ B ∧ row = fun i => (ω i s : ℚ)} = ⊤) ∧
      (∀ ℓ m₀ : ℕ, ∃ m, m₀ ≤ m ∧ ∀ e, m ≤ e → e ≤ m + ℓ → ∀ i, ω i (2 ^ e) = 0) ∧
      (∀ i, {e : ℕ | ω i (2 ^ e) ≠ 0}.Infinite) ∧
      (∀ i, ¬ ∃ (r : ℕ) (c : Fin r → K) (e₀ : ℕ), ∀ e, e₀ ≤ e →
        (ω i (2 ^ (e + r)) : K) = ∑ j : Fin r, c j * (ω i (2 ^ (e + j.val)) : K)) ∧
      ∀ c : Fin 3 → K, {s : ℕ | ∑ i, c i * (ω i s : K) ≠ 0}.Finite → c = 0 := by
  refine ⟨weights b, fun i s h => weights_support b i h, weights_log b, independent_functions hb,
    ⟨((limit b 0 : ℝ) : ℂ), ((limit b 1 : ℝ) : ℂ), fun i => ?_, ?_⟩, band_condition_fails hb, long_gap hb,
    infinitely_often hb, no_recurrence hb, independent_mod_finite hb⟩
  · have h := absolute_value hb i
    have e : ((value b i : ℝ) : ℂ) = ![((limit b 0 : ℝ) : ℂ), ((limit b 1 : ℝ) : ℂ),
        ((limit b 0 : ℝ) : ℂ) * ((limit b 1 : ℝ) : ℂ)] i := by
      fin_cases i <;> simp [value]
    rwa [e] at h
  · have h := independent_complex hb
    have e : (fun i : Fin 2 => ((limit b i : ℝ) : ℂ)) =
        ![((limit b 0 : ℝ) : ℂ), ((limit b 1 : ℝ) : ℂ)] := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at h

end CandidateI.Printed.SparseBands
