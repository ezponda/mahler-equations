import CandidateII.Mixed.ConstTower
import CandidateII.Mixed.ConstChart

/-!
# Coefficients and values of the constant series

The coefficients of the resolvent series are rational. `U_map`: the series over a number field `E`
maps to the series over `K`. `const_controlled`: over a number field, the finitely many series
`W_{[j]}`, `j ≤ r`, have coefficients of polynomial growth at every archimedean place and denominators
dividing a power `b^{O(log n)}` (condition (ii) of Proposition `core:criterion`), with the dyadic
induction of the stable development (`II108.closeBox`). `cSer_value`: the value of `W_{[j]}(x^n)` at
`(α^{q^H})^{q^k}` is the coordinate of the constant tower at level `H + k`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II108
open scoped Classical

section Series
variable {E : Type} [Field E] [CharZero E] {q : ℕ}

theorem sol_series (hq : 2 ≤ q) (T : ℕ →₀ ℚ) (hT : ∀ d ∈ T.support, d ≠ 0)
    (g : ArithmeticFunction E) : toSeries (sol q T g) = toSeries g +
      ∑ d ∈ T.support, PowerSeries.C ((T d : ℚ) : E) * dilate (q * d) (toSeries (sol q T g)) := by
  have hq0 : q ≠ 0 := by omega
  conv_lhs => rw [sol_eq (by omega) T g]
  rw [toSeries_add, toSeries_dil_mul hq0, toSeries_op_mul T hT, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, PowerSeries.expand_C, dilate, dilate, dite_eq_right (hT d hd),
    dite_eq_right (mul_ne_zero hq0 (hT d hd)), ← PowerSeries.expand_mul]

theorem sol_apply (hq : 2 ≤ q) (T : ℕ →₀ ℚ) (hT : ∀ d ∈ T.support, d ≠ 0)
    (g : ArithmeticFunction E) (n : ℕ) : sol q T g n = g n +
      ∑ d ∈ T.support, ((T d : ℚ) : E) * if q * d ∣ n then sol q T g (n / (q * d)) else 0 := by
  have h := congrArg (PowerSeries.coeff n) (sol_series hq T hT g)
  rw [map_add, map_sum, toSeries, PowerSeries.coeff_mk, toSeries, PowerSeries.coeff_mk] at h
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun d hd => ?_))
  rw [PowerSeries.coeff_C_mul, coeff_dilate (mul_ne_zero (by omega) (hT d hd))]
  split
  · rw [PowerSeries.coeff_mk]
  · rfl

variable {K : Type} [Field K] [CharZero K] (ι : E →+* K)

theorem sol_map (hq : 2 ≤ q) (T : ℕ →₀ ℚ) (hT : ∀ d ∈ T.support, d ≠ 0)
    (g : ArithmeticFunction E) (g' : ArithmeticFunction K) (hg : ∀ n, ι (g n) = g' n) (n : ℕ) :
    ι (sol q T g n) = sol q T g' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [sol_apply hq T hT g, sol_apply hq T hT g', map_add, hg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [map_mul, map_ratCast]
    congr 1
    split
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.zero_div, ArithmeticFunction.map_zero, ArithmeticFunction.map_zero, map_zero]
      · refine ih _ (Nat.div_lt_self hn ?_)
        have := Nat.pos_of_ne_zero (hT d hd)
        nlinarith
    · exact map_zero ι

omit [CharZero E] [CharZero K] in
theorem dil_mul_map (d : ℕ) (hd : d ≠ 0) (f : ArithmeticFunction E) (f' : ArithmeticFunction K)
    (h : ∀ n, ι (f n) = f' n) (n : ℕ) :
    ι ((dil d * f : ArithmeticFunction E) n) = (dil d * f' : ArithmeticFunction K) n := by
  rw [dil_mul_apply hd, dil_mul_apply hd]
  split
  · exact h _
  · exact map_zero ι

/-- The resolvent series have rational coefficients. -/
theorem U_map (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ) (hT : ∀ j, ∀ d ∈ (T j).support, d ≠ 0) (j n : ℕ) :
    ι ((U q T j : ArithmeticFunction E) n) = (U q T j : ArithmeticFunction K) n := by
  induction j generalizing n with
  | zero =>
    refine sol_map ι hq _ (hT 0) _ _ (fun n => ?_) n
    rw [theta_apply, theta_apply]
    split
    · exact map_zero ι
    · exact map_one ι
  | succ j ih =>
    exact sol_map ι hq _ (hT _) _ _ (dil_mul_map ι q (by omega) _ _ ih) n

theorem U_series_map (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ) (hT : ∀ j, ∀ d ∈ (T j).support, d ≠ 0) (j : ℕ) :
    PowerSeries.map ι (toSeries (U q T j : ArithmeticFunction E)) =
      toSeries (U q T j : ArithmeticFunction K) := by
  ext n
  rw [PowerSeries.coeff_map, toSeries, toSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact U_map ι hq T hT j n

end Series

section Control
variable {E : Type} [Field E] [NumberField E] {q : ℕ}

theorem fast_sol (𝒰 : Set (PowerSeries E)) (hq : 2 ≤ q) (T : ℕ →₀ ℚ) (hT : ∀ d ∈ T.support, d ≠ 0)
    (g : ArithmeticFunction E) (hg : fast 𝒰 (toSeries g)) (hm : toSeries (sol q T g) ∈ 𝒰) :
    fast 𝒰 (toSeries (sol q T g)) := by
  rw [sol_series hq T hT g]
  refine hg.add (fast.sum _ _ fun d hd => ?_)
  have h1 : 1 < q * d := by
    have := Nat.pos_of_ne_zero (hT d hd)
    nlinarith
  rw [dilate, dite_eq_right (by omega : q * d ≠ 0), ← Polynomial.coe_C]
  exact (fast.shift hm _ h1).poly _

theorem fast_theta (𝒰 : Set (PowerSeries E)) : fast 𝒰 (toSeries (theta : ArithmeticFunction E)) := by
  refine fixedBox.fastAt ⟨1, 1, le_rfl, le_rfl, fun k n _ => ?_⟩
  rw [one_pow, toSeries, PowerSeries.coeff_mk, theta_apply]
  split
  · exact bounded.zero
  · exact bounded.one

/-- **Coefficient bounds of the constant series**, uniform in the finite chain. -/
theorem const_controlled (E : Type) [Field E] [NumberField E] (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, d ≠ 0) (r : ℕ) :
    ∃ b c : ℕ, 1 ≤ b ∧ ∀ j < r, controlled b c (toSeries (U q T j : ArithmeticFunction E)) := by
  let 𝒰 : Set (PowerSeries E) := (fun j => toSeries (U q T j : ArithmeticFunction E)) '' Set.Iio r
  have fin : 𝒰.Finite := (Set.finite_Iio r).image _
  have mem : ∀ j < r, toSeries (U q T j : ArithmeticFunction E) ∈ 𝒰 := fun j hj => ⟨j, hj, rfl⟩
  have all : ∀ j < r, fast 𝒰 (toSeries (U q T j : ArithmeticFunction E)) := by
    intro j hj
    rcases j with _ | j
    · exact fast_sol 𝒰 hq (T 0) (hT 0) theta (fast_theta 𝒰) (mem 0 hj)
    · refine fast_sol 𝒰 hq (T (j + 1)) (hT _) (dil q * U q T j) ?_ (mem _ hj)
      rw [toSeries_dil_mul (by omega : q ≠ 0)]
      exact fast.shift (mem j (by omega)) q (by omega)
  have gr : ∀ j ∈ Finset.range r, grows (toSeries (U q T j : ArithmeticFunction E)) := by
    intro j hj
    refine closeBox fin ?_ ?_ (mem j (Finset.mem_range.mp hj))
    · rintro _ ⟨i, -, rfl⟩
      change PowerSeries.coeff 0 (toSeries _) = 0
      rw [toSeries, PowerSeries.coeff_mk, ArithmeticFunction.map_zero]
    · rintro _ ⟨i, hi, rfl⟩
      exact all i hi
  obtain ⟨A, B, _, hB, h⟩ := common (Finset.range r)
    (fun j a b => ∀ k, box k (a ^ (k + 1)) (b ^ (k + 1)) (toSeries (U q T j : ArithmeticFunction E))) gr
  refine ⟨B, 3 * A + 6, hB, fun j hj => toControlled ?_⟩
  obtain ⟨a, b, le, dv, hs⟩ := h j (Finset.mem_range.mpr hj)
  intro k n hn
  exact (hs k n hn).mono (Nat.pow_le_pow_left le _) (pow_dvd_pow_of_dvd dv _)

omit [NumberField E] in
theorem controlled.mono {b b' c c' : ℕ} {f : PowerSeries E} (h : controlled b c f) (hb : b ∣ b')
    (hc : c ≤ c') : controlled b' c' f := by
  intro T n hn
  obtain ⟨h1, h2⟩ := h T n hn
  have T1 : (1 : ℝ) ≤ T + 2 := by linarith [Nat.cast_nonneg (α := ℝ) T]
  refine ⟨fun τ => (h1 τ).trans (pow_le_pow_right₀ T1 hc), ?_⟩
  obtain ⟨d, rfl⟩ := hb
  have le : ⌈((c : ℝ) + 1) * Real.log (T + 2)⌉₊ ≤ ⌈((c' : ℝ) + 1) * Real.log (T + 2)⌉₊ := by
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg T1))
    have : (c : ℝ) ≤ c' := Nat.cast_le.mpr hc
    linarith
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le le
  rw [he, Nat.cast_mul, mul_pow, pow_add]
  have hd : IsIntegral ℤ ((b : E) ^ e * (d : E) ^ (⌈((c : ℝ) + 1) * Real.log (T + 2)⌉₊ + e)) :=
    ((isIntegral_natCast (R := ℤ) b).pow _).mul ((isIntegral_natCast (R := ℤ) d).pow _)
  convert h2.mul hd using 1
  ring

end Control

section Values
variable {K : Type} [Field K] {Ω : Type} [NormedField Ω] [Algebra K Ω]

theorem polyBounded_conv {f : ArithmeticFunction K} (hf : PolyBounded Ω f) {z : Ω} (hz : ‖z‖ < 1) :
    II181.conv z (toSeries f) := by
  obtain ⟨M, e, _, hb⟩ := hf
  have hg : Summable (fun n : ℕ => M * ((n : ℝ) ^ e * ‖z‖ ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one e (by rwa [norm_norm])).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg
  rw [II181.term, toSeries, PowerSeries.coeff_mk, norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb n) (by positivity)

/-- The value of `W_{[j]}(x^n)` at the point `(α^{q^H})^{q^k}`. -/
theorem cSer_value {l q r : ℕ} (Es : Fin r → ConstEq l q) (hq : 2 ≤ q) (α : K)
    (hz : ‖algebraMap K Ω α‖ < 1) (H k : ℕ) (x : ChainIndex q r) :
    II181.atVal ((algebraMap K Ω α ^ q ^ H) ^ q ^ k) (cSer K Es x)
      (chainValue Ω q (chainSymbols Es) α (H + k) x) := by
  have e : ((algebraMap K Ω α ^ q ^ H) ^ q ^ k) ^ x.val.2 =
      algebraMap K Ω α ^ (q ^ (H + k) * x.val.2) := by
    rw [← pow_mul, ← pow_mul, pow_add, mul_assoc]
  have hx := x.property.2.1
  refine II181.atVal.expandAt _ _ ⟨?_, ?_⟩
  · refine polyBounded_conv (polyBounded_U hq _ _) ?_
    rw [e, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
  · rw [e]
    unfold II181.ev II181.term chainValue ev
    exact tsum_congr fun n => by rw [toSeries, PowerSeries.coeff_mk]

end Values

end CandidateII.Mixed
