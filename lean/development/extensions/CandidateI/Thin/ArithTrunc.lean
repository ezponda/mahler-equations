import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The truncation step of Lemma `transfer` (Article I-R9), for a general `d'`

Printed (transfer.tex, step `transfertrunc`, used with `d' = d` in Lemma `transfer` and with
`d' = 2d` in Lemma `thintransfer`): for a positive integer `a_α` with `a_α α` integral, a common
integral denominator `Q_τ` of the evaluated prefix `τ(α)` with cleared houses `≤ h_τ`, every
`0 ≤ j ≤ H` and `|ν| ≤ d'`, the integer `Q = a_α^H Q_τ^{d'}` clears every coefficient of
`α^j (Y - τ(α))^ν`, with cleared house `≤ e^{c_α H} 2^{d'} Q_τ^{d'} h_τ^{d'}`; hence `log Q`
and the logarithms of the cleared houses are `≤ (c_α + 1) H` as soon as
`d' (log Q_τ + log h_τ + log 2) ≤ H` (the printed "for fixed `d'` and large `H`", given the
prefix bounds `log Q_τ, log h_τ = O(H/M^2)`).

`c_α = log a_α + max_ς log^+|ς α|` is written `log a_α + max 0 (log (house α))`, since
`house α = max_ς |ς α|` and `log^+` is monotone. The coefficient of `Y^{ν'}` in
`α^j (Y - τ)^ν` is written out as in the printed proof (`transCoeff`); the bounds hold for every
`ν'` (for `ν' ≤ ν` these are the coefficients).
-/

set_option autoImplicit false
open Real Finset NumberField

namespace CandidateI.Thin.Arith
noncomputable section

variable {E : Type*} [Field E] [NumberField E]

theorem house_one' : house (1 : E) = 1 := by
  simpa using house_intCast (K := E) 1

theorem house_natCast' (n : ℕ) : house (n : E) = n := by
  have h := house_intCast (K := E) n
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem house_neg' (x : E) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem house_prod_le' {ι : Type*} (s : Finset ι) (f : ι → E) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  refine Finset.induction_on s (by simp [house_one']) ?_
  intro a s ha ih
  rw [prod_insert ha, prod_insert ha]
  exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

/-- `c_α = log a_α + max_ς log^+|ς α|`. -/
def calpha (aα : ℕ) (α : E) : ℝ := Real.log aα + max 0 (Real.log (house α))

theorem pow_house_le (α : E) {j H : ℕ} (hj : j ≤ H) :
    house α ^ j ≤ exp (max 0 (Real.log (house α))) ^ H := by
  have h1 : house α ≤ exp (max 0 (Real.log (house α))) := by
    rcases (house_nonneg α).eq_or_lt with h | h
    · rw [← h]
      exact (exp_pos _).le
    · calc house α = exp (Real.log (house α)) := (exp_log h).symm
        _ ≤ _ := exp_le_exp.mpr (le_max_right _ _)
  have h2 : 1 ≤ exp (max 0 (Real.log (house α))) := one_le_exp (le_max_left _ _)
  calc house α ^ j ≤ exp (max 0 (Real.log (house α))) ^ j :=
        pow_le_pow_left₀ (house_nonneg α) h1 j
    _ ≤ _ := pow_le_pow_right₀ h2 hj

variable {ι : Type*} [Fintype ι]

/-- The coefficient of `Y^{ν'}` in `α^j (Y - τ)^ν`:
`α^j Π_l binom(ν_l, ν'_l) (-τ_l)^{ν_l - ν'_l}`. -/
def transCoeff (α : E) (τ : ι → E) (j : ℕ) (ν ν' : ι → ℕ) : E :=
  α ^ j * ∏ l, ((Nat.choose (ν l) (ν' l) : E) * (-τ l) ^ (ν l - ν' l))

/-- **Truncation step, clearing**: `Q = a_α^H Q_τ^{d'}` clears the coefficient of `Y^{ν'}` in
`α^j (Y - τ)^ν` for `j ≤ H`, `|ν| ≤ d'`, with cleared house
`≤ e^{c_α H} 2^{d'} Q_τ^{d'} h_τ^{d'}`. -/
theorem trunc_clear (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    (τ : ι → E) {Qτ : ℕ} (hQ : 0 < Qτ) (hτ : ∀ l, IsIntegral ℤ ((Qτ : E) * τ l))
    {hτ' : ℝ} (h1 : 1 ≤ hτ') (hh : ∀ l, house ((Qτ : E) * τ l) ≤ hτ')
    {d' H j : ℕ} (hj : j ≤ H) {ν ν' : ι → ℕ} (hν : ∑ l, ν l ≤ d') :
    IsIntegral ℤ (((aα ^ H * Qτ ^ d' : ℕ) : E) * transCoeff α τ j ν ν') ∧
      house (((aα ^ H * Qτ ^ d' : ℕ) : E) * transCoeff α τ j ν ν') ≤
        exp (calpha aα α * H) * (2 ^ d' * Qτ ^ d' * hτ' ^ d') := by
  have hes : ∑ l, (ν l - ν' l) ≤ d' :=
    (Finset.sum_le_sum fun l _ => Nat.sub_le _ _).trans hν
  have key : ((aα ^ H * Qτ ^ d' : ℕ) : E) * transCoeff α τ j ν ν' =
      ((aα : E) ^ (H - j) * ((aα : E) * α) ^ j) *
        ((Qτ : E) ^ (d' - ∑ l, (ν l - ν' l)) *
          ∏ l, ((Nat.choose (ν l) (ν' l) : E) * (-((Qτ : E) * τ l)) ^ (ν l - ν' l))) := by
    have hA : (aα : E) ^ H = (aα : E) ^ (H - j) * (aα : E) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have hB : (Qτ : E) ^ d' =
        (Qτ : E) ^ (d' - ∑ l, (ν l - ν' l)) * ∏ l, (Qτ : E) ^ (ν l - ν' l) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hes]
    have hC : ∏ l, ((Nat.choose (ν l) (ν' l) : E) * (-((Qτ : E) * τ l)) ^ (ν l - ν' l)) =
        (∏ l, ((Nat.choose (ν l) (ν' l) : E) * (-τ l) ^ (ν l - ν' l))) *
          ∏ l, (Qτ : E) ^ (ν l - ν' l) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [show -((Qτ : E) * τ l) = (Qτ : E) * (-τ l) by ring, mul_pow]
      ring
    rw [transCoeff, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hA, hB, hC, mul_pow]
    ring
  have intX : IsIntegral ℤ ((aα : E) ^ (H - j) * ((aα : E) * α) ^ j) :=
    ((isIntegral_natCast aα).pow _).mul (hint.pow _)
  have intY : IsIntegral ℤ ((Qτ : E) ^ (d' - ∑ l, (ν l - ν' l)) *
      ∏ l, ((Nat.choose (ν l) (ν' l) : E) * (-((Qτ : E) * τ l)) ^ (ν l - ν' l))) :=
    ((isIntegral_natCast Qτ).pow _).mul
      (IsIntegral.prod _ fun l _ => (isIntegral_natCast _).mul ((hτ l).neg.pow _))
  have hX : house ((aα : E) ^ (H - j) * ((aα : E) * α) ^ j) ≤ exp (calpha aα α * H) := by
    calc house ((aα : E) ^ (H - j) * ((aα : E) * α) ^ j)
        ≤ house ((aα : E) ^ (H - j)) * house (((aα : E) * α) ^ j) := house_mul_le _ _
      _ = (aα : ℝ) ^ (H - j) * ((aα : ℝ) ^ j * house α ^ j) := by
          rw [house_pow, house_pow, house_natCast', house_nat_mul, mul_pow]
      _ = (aα : ℝ) ^ H * house α ^ j := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
      _ ≤ (aα : ℝ) ^ H * exp (max 0 (Real.log (house α))) ^ H :=
          mul_le_mul_of_nonneg_left (pow_house_le α hj) (by positivity)
      _ = exp (calpha aα α * H) := by
          rw [calpha, add_mul, exp_add, mul_comm (Real.log _), mul_comm (max _ _),
            Real.exp_nat_mul, Real.exp_nat_mul, exp_log (by exact_mod_cast haα)]
  have hY : house ((Qτ : E) ^ (d' - ∑ l, (ν l - ν' l)) *
      ∏ l, ((Nat.choose (ν l) (ν' l) : E) * (-((Qτ : E) * τ l)) ^ (ν l - ν' l))) ≤
        2 ^ d' * Qτ ^ d' * hτ' ^ d' := by
    calc _ ≤ house ((Qτ : E) ^ (d' - ∑ l, (ν l - ν' l))) *
          house (∏ l, ((Nat.choose (ν l) (ν' l) : E) * (-((Qτ : E) * τ l)) ^ (ν l - ν' l))) :=
          house_mul_le _ _
      _ ≤ (Qτ : ℝ) ^ (d' - ∑ l, (ν l - ν' l)) *
          ∏ l, ((Nat.choose (ν l) (ν' l) : ℝ) * hτ' ^ (ν l - ν' l)) := by
          rw [house_pow, house_natCast']
          refine mul_le_mul_of_nonneg_left ((house_prod_le' _ _).trans
            (Finset.prod_le_prod₀ (fun l _ => house_nonneg _) fun l _ => ?_)) (by positivity)
          rw [house_nat_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [house_pow, house_neg']
          exact pow_le_pow_left₀ (house_nonneg _) (hh l) _
      _ ≤ (Qτ : ℝ) ^ d' * (2 ^ d' * hτ' ^ d') := by
          refine mul_le_mul (pow_le_pow_right₀ (Nat.one_le_cast.mpr hQ) (Nat.sub_le _ _)) ?_
            (by positivity) (by positivity)
          rw [Finset.prod_mul_distrib]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · calc ∏ l, (Nat.choose (ν l) (ν' l) : ℝ) ≤ ∏ l, (2 : ℝ) ^ (ν l) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity)
                  fun l _ => by exact_mod_cast Nat.choose_le_two_pow _ _
              _ = 2 ^ ∑ l, ν l := Finset.prod_pow_eq_pow_sum _ _ _
              _ ≤ 2 ^ d' := pow_le_pow_right₀ (by norm_num) hν
          · rw [Finset.prod_pow_eq_pow_sum]
            exact pow_le_pow_right₀ h1 hes
      _ = 2 ^ d' * Qτ ^ d' * hτ' ^ d' := by ring
  rw [key]
  exact ⟨intX.mul intY,
    (house_mul_le _ _).trans (mul_le_mul hX hY (house_nonneg _) (exp_pos _).le)⟩

/-- **Truncation step, sizes**: if `d' (log Q_τ + log h_τ + log 2) ≤ H`, then
`log Q ≤ (c_α+1) H` and every cleared house is `≤ exp((c_α+1) H)`, uniformly in `j ≤ H`,
`|ν| ≤ d'` and `ν' ≤ ν`. -/
theorem trunc_large (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    (τ : ι → E) {Qτ : ℕ} (hQ : 0 < Qτ) (hτ : ∀ l, IsIntegral ℤ ((Qτ : E) * τ l))
    {hτ' : ℝ} (h1 : 1 ≤ hτ') (hh : ∀ l, house ((Qτ : E) * τ l) ≤ hτ') {d' H : ℕ}
    (small : (d' : ℝ) * (Real.log Qτ + Real.log hτ' + Real.log 2) ≤ H) :
    Real.log ((aα ^ H * Qτ ^ d' : ℕ) : ℝ) ≤ (calpha aα α + 1) * H ∧
      ∀ j ≤ H, ∀ ν ν' : ι → ℕ, ∑ l, ν l ≤ d' →
        IsIntegral ℤ (((aα ^ H * Qτ ^ d' : ℕ) : E) * transCoeff α τ j ν ν') ∧
          house (((aα ^ H * Qτ ^ d' : ℕ) : E) * transCoeff α τ j ν ν') ≤
            exp ((calpha aα α + 1) * H) := by
  have la : 0 < (aα : ℝ) := by exact_mod_cast haα
  have lq : 0 < (Qτ : ℝ) := by exact_mod_cast hQ
  have lh : 0 ≤ Real.log hτ' := Real.log_nonneg h1
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : (0 : ℝ) ≤ d' := Nat.cast_nonneg _
  have cge : Real.log aα ≤ calpha aα α := le_add_of_nonneg_right (le_max_left _ _)
  refine ⟨?_, fun j hj ν ν' hν => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have : (d' : ℝ) * Real.log Qτ ≤ H := by nlinarith [mul_nonneg hd lh, mul_nonneg hd l2]
    nlinarith [mul_le_mul_of_nonneg_left cge (Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  · obtain ⟨hi, hb⟩ := trunc_clear (ν' := ν') α haα hint τ hQ hτ h1 hh hj hν
    refine ⟨hi, hb.trans ?_⟩
    have e : (2 : ℝ) ^ d' * Qτ ^ d' * hτ' ^ d' =
        exp (d' * (Real.log Qτ + Real.log hτ' + Real.log 2)) := by
      rw [Real.exp_nat_mul, exp_add, exp_add, exp_log lq, exp_log (by linarith),
        exp_log (by norm_num)]
      ring
    rw [e, ← exp_add, exp_le_exp]
    nlinarith

/-- The prefix bounds `log Q_τ, log h_τ ≤ K_τ H / M^2` (`M = log H`) give the smallness
hypothesis of `trunc_large` for all `H ≥ H_0(d', K_τ)`. -/
theorem trunc_eventually (d' : ℕ) {Kτ : ℝ} (hK : 0 ≤ Kτ) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ lq lh : ℝ,
      lq ≤ Kτ * H / Real.log H ^ 2 → lh ≤ Kτ * H / Real.log H ^ 2 →
        (d' : ℝ) * (lq + lh + Real.log 2) ≤ H := by
  set a : ℝ := 4 * d' * Kτ + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith [(Nat.cast_nonneg d' : (0 : ℝ) ≤ d')]
  refine ⟨max (exp a) (2 * d' * Real.log 2 + 1), lt_of_lt_of_le (exp_pos a) (le_max_left _ _),
    fun H hH lq lh hq hh => ?_⟩
  have hHa : exp a ≤ H := (le_max_left _ _).trans hH
  have hH2 : 2 * d' * Real.log 2 + 1 ≤ H := (le_max_right _ _).trans hH
  have hHpos : 0 < H := lt_of_lt_of_le (exp_pos a) hHa
  have hM : a ≤ Real.log H := by
    rw [← Real.log_exp a]
    exact Real.log_le_log (exp_pos a) hHa
  have hM1 : 1 ≤ Real.log H := ha1.trans hM
  have hM2 : a ≤ Real.log H ^ 2 := by nlinarith
  have hMpos : 0 < Real.log H ^ 2 := by positivity
  have hd : (0 : ℝ) ≤ d' := Nat.cast_nonneg _
  have key : (d' : ℝ) * (2 * (Kτ * H / Real.log H ^ 2)) ≤ H / 2 := by
    rw [show (d' : ℝ) * (2 * (Kτ * H / Real.log H ^ 2)) = (2 * d' * Kτ * H) / Real.log H ^ 2 by
      ring, div_le_iff₀ hMpos]
    have : 4 * d' * Kτ ≤ Real.log H ^ 2 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hd hK) hHpos.le]
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc (d' : ℝ) * (lq + lh + Real.log 2)
      ≤ (d' : ℝ) * (2 * (Kτ * H / Real.log H ^ 2)) + d' * Real.log 2 := by nlinarith
    _ ≤ H := by linarith

/-- **The truncation step for `d'`, for all large `H`** (printed form): given the prefix bounds
`log Q_τ, log h_τ ≤ K_τ H / M^2`, there is `H_0` (depending on `d'` and `K_τ` only) such that
for `H ≥ H_0` the integer `Q = a_α^H Q_τ^{d'}` has `log Q ≤ (c_α + 1) H` and clears every
coefficient of `α^j (Y - τ(α))^ν`, `j ≤ H`, `|ν| ≤ d'`, with house `≤ exp((c_α + 1) H)`. -/
theorem trunc_printed {ι : Type*} [Fintype ι] (d' : ℕ) {Kτ : ℝ} (hK : 0 ≤ Kτ) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℕ, H₀ ≤ H → ∀ (α : E) {aα : ℕ}, 0 < aα →
      IsIntegral ℤ ((aα : E) * α) → ∀ (τ : ι → E) {Qτ : ℕ}, 0 < Qτ →
      (∀ l, IsIntegral ℤ ((Qτ : E) * τ l)) → ∀ {hτ' : ℝ}, 1 ≤ hτ' →
      (∀ l, house ((Qτ : E) * τ l) ≤ hτ') →
      Real.log Qτ ≤ Kτ * H / Real.log H ^ 2 → Real.log hτ' ≤ Kτ * H / Real.log H ^ 2 →
      Real.log ((aα ^ H * Qτ ^ d' : ℕ) : ℝ) ≤ (calpha aα α + 1) * H ∧
        ∀ j ≤ H, ∀ ν ν' : ι → ℕ, ∑ l, ν l ≤ d' →
          IsIntegral ℤ (((aα ^ H * Qτ ^ d' : ℕ) : E) * transCoeff α τ j ν ν') ∧
            house (((aα ^ H * Qτ ^ d' : ℕ) : E) * transCoeff α τ j ν ν') ≤
              exp ((calpha aα α + 1) * H) := by
  obtain ⟨H₀, hH₀, ev⟩ := trunc_eventually d' hK
  exact ⟨H₀, hH₀, fun H hH α _ haα hint τ _ hQ hτ _ h1 hh hq hhτ =>
    trunc_large α haα hint τ hQ hτ h1 hh (ev H hH _ _ hq hhτ)⟩

end

end CandidateI.Thin.Arith
