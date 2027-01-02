import CandidateI.Thin.PhaseScale
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Lemma `thinnr` (no short relations), conditional on Lemma `ev`

Article I, Lemma `thinnr` (`papers/I/thin.tex`) and Lemma `ev` (`papers/I/normal.tex`, "Minimal
sums"). Lemma `ev` rests on the subspace theorem (input (a)) and is not proved here: it enters
as the named hypothesis `MinimalSumsHypothesis S`, with `b(y) = |y| ∏_{p∈S} |y|_p` (`bS`) and
`ht(a/b) = max(|a|, |b|)` in lowest terms (`ht`). A finite family of integers is a finset `T`
of an index type with a function `y`; this is the printed "nonzero integers `y_i`" with the
length bound `|T| ≤ len`.

`no_relations` is the printed lemma: under the family conditions of Lemma `thinfam`(i)
(`Δ ≤ β_i ≤ 1`, `Σ_i (1 − β_i) = 1 − Δ`), `H^{β_i}/c_S ≤ D_i(H)` and `b(D_i(H)) = 1`, and
`0 < σ ≤ Δ²/(100(m+1))`, condition (NR) holds for all large `H` (in the form used by
`CandidateI.Thin.box`). The proof is the printed one, made direct: the minimal zero subsum is
chosen among the subsets of `{0, 1, ..., m}` containing `0`, and the threshold is explicit in
terms of the `L₀` of Lemma `ev` (`nr_at`).
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Real Finset Filter

noncomputable section

/-- `b(y) = |y| ∏_{p∈S} |y|_p`. -/
def bS (S : Finset ℕ) (y : ℤ) : ℚ := |(y : ℚ)| * ∏ p ∈ S, padicNorm p (y : ℚ)

/-- `ht(a/b) = max(|a|, |b|)` in lowest terms. -/
def ht (r : ℚ) : ℕ := max r.num.natAbs r.den

/-- **Lemma `ev`** (minimal sums), the named hypothesis. -/
def MinimalSumsHypothesis (S : Finset ℕ) : Prop :=
  ∀ γ ε : ℝ, 0 < γ → 0 < ε → ∀ len : ℕ, ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    ∀ (α : Type) [DecidableEq α] (T : Finset α) (y : α → ℤ), T.card ≤ len →
      (∀ i ∈ T, y i ≠ 0) → ∑ i ∈ T, y i = 0 →
      (∀ J ⊆ T, J.Nonempty → J ≠ T → ∑ i ∈ J, y i ≠ 0) →
      ((∏ i ∈ T, bS S (y i) : ℚ) : ℝ) ≤ L ^ γ →
      ∀ i ∈ T, ∀ j ∈ T, (ht ((y i : ℚ) / y j) : ℝ) ≤ L ^ (γ + ε)

theorem bS_nonneg (S : Finset ℕ) (y : ℤ) : 0 ≤ bS S y :=
  mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ => padicNorm.nonneg _)

theorem bS_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (y : ℤ) : bS S y ≤ |(y : ℚ)| := by
  unfold bS
  have : ∏ p ∈ S, padicNorm p (y : ℚ) ≤ 1 :=
    prod_le_one₀ (fun p _ => padicNorm.nonneg _) (fun p hp => by
      have := Fact.mk (hS p hp)
      exact padicNorm.of_int y)
  exact mul_le_of_le_one_right (abs_nonneg _) this

theorem bS_mul (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (x y : ℤ) :
    bS S (x * y) = bS S x * bS S y := by
  unfold bS
  have h : ∏ p ∈ S, padicNorm p ((x * y : ℤ) : ℚ) =
      (∏ p ∈ S, padicNorm p (x : ℚ)) * ∏ p ∈ S, padicNorm p (y : ℚ) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have := Fact.mk (hS p hp)
    rw [Int.cast_mul]
    exact padicNorm.mul _ _
  rw [h, Int.cast_mul, abs_mul]
  ring

/-- `b(x) ≤ |x|/D` when `D ∣ x` and `b(D) = 1`. -/
theorem bS_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {D x : ℤ} (hb : bS S D = 1)
    (hD : 0 < D) (h : D ∣ x) : ((bS S x : ℚ) : ℝ) ≤ |(x : ℝ)| / D := by
  obtain ⟨z, rfl⟩ := h
  rw [bS_mul S hS, hb, one_mul]
  have h1 : ((bS S z : ℚ) : ℝ) ≤ |(z : ℝ)| := by
    have := bS_le S hS z
    exact_mod_cast this
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ hDR, Int.cast_mul, abs_mul, abs_of_pos hDR]
  nlinarith

theorem abs_le_ht (r : ℚ) : |(r : ℝ)| ≤ (ht r : ℝ) := by
  have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hn : |(r.num : ℝ)| ≤ (ht r : ℝ) := by
    unfold ht
    rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact le_max_left _ _
  rw [h1, abs_div, abs_of_pos (by linarith : (0 : ℝ) < r.den), div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (r.num : ℝ)]

/-- The minimal zero subsum through the index `none`. -/
theorem minimal_through {m : ℕ} (z : Option (Fin m) → ℤ) (h0 : z none ≠ 0)
    (hs : ∑ o, z o = 0) :
    ∃ T : Finset (Option (Fin m)), none ∈ T ∧ ∑ o ∈ T, z o = 0 ∧
      (∀ o ∈ T, z o ≠ 0) ∧ (∀ J ⊆ T, J.Nonempty → J ≠ T → ∑ o ∈ J, z o ≠ 0) := by
  classical
  have hne : (univ.filter (fun T : Finset (Option (Fin m)) =>
      none ∈ T ∧ ∑ o ∈ T, z o = 0)).Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, mem_univ _, hs⟩⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image _ card hne
  obtain ⟨-, hnT, hsT⟩ := mem_filter.mp hT
  have small : ∀ J ⊆ T, J ≠ T → none ∈ J → ∑ o ∈ J, z o ≠ 0 := by
    intro J hJ hJT hn hz
    have h1 := hmin J (mem_filter.mpr ⟨mem_univ _, hn, hz⟩)
    have h2 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ, hJT⟩)
    omega
  refine ⟨T, hnT, hsT, fun o ho hzo => ?_, fun J hJ hJne hJT hz => ?_⟩
  · by_cases hon : o = none
    · rw [hon] at hzo
      exact h0 hzo
    · apply small (T.erase o) (erase_subset _ _) (fun e => by
        have h3 : o ∈ T.erase o := by rw [e]; exact ho
        exact (mem_erase.mp h3).1 rfl)
        (mem_erase.mpr ⟨fun e => hon e.symm, hnT⟩)
      rw [← add_sum_erase T z ho, hzo, zero_add] at hsT
      exact hsT
  · by_cases hn : none ∈ J
    · exact small J hJ hJT hn hz
    · apply small (T \ J) sdiff_subset (fun e => by
        obtain ⟨o, ho⟩ := hJne
        have : o ∈ T \ J := by rw [e]; exact hJ ho
        exact (mem_sdiff.mp this).2 ho)
        (mem_sdiff.mpr ⟨hnT, hn⟩)
      rw [sum_sdiff_eq_sub hJ, hsT, hz, sub_zero]

/-- The family bound `∏_T b ≤ c_S^m Y H^{3mσ−Δ}` of the printed proof. -/
theorem prod_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {m : ℕ} {Δ σ cS H : ℝ}
    (hcS : 1 ≤ cS) (hH : 1 ≤ H) (β : Fin m → ℝ) (hβ1 : ∀ i, β i ≤ 1)
    (hsum : ∑ i, (1 - β i) = 1 - Δ) (hσ : 0 ≤ σ)
    (D : Fin m → ℕ) (hDlow : ∀ i, H ^ β i / cS ≤ D i) (hDpos : ∀ i, 0 < D i)
    (hb : ∀ i, bS S (D i : ℤ) = 1) (x : Fin m → ℤ) (hd : ∀ i, (D i : ℤ) ∣ x i)
    (hx : ∀ i, |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) (z : Option (Fin m) → ℤ)
    (hz : ∀ i, z (some i) = x i) (hz0 : |(z none : ℝ)| ≤ H ^ (3 * σ))
    (T : Finset (Option (Fin m))) (hnT : none ∈ T) (il : Fin m) (hil : some il ∈ T) :
    ((∏ o ∈ T, bS S (z o) : ℚ) : ℝ) ≤ cS ^ m * |(x il : ℝ)| * H ^ (3 * m * σ - Δ) := by
  classical
  have hH0 : 0 < H := by linarith
  have hHe : ∀ e : ℝ, 0 < H ^ e := fun e => Real.rpow_pos_of_pos hH0 e
  let g : Option (Fin m) → ℝ := fun o => o.elim (H ^ (3 * σ))
    (fun i => cS * H ^ (1 + 3 * σ - β i) *
      (if i = il then |(x il : ℝ)| / H ^ (1 + 3 * σ) else 1))
  -- each factor
  have hbx : ∀ i, ((bS S (x i) : ℚ) : ℝ) ≤ |(x i : ℝ)| * cS / H ^ β i := by
    intro i
    have h1 := bS_dvd S hS (hb i) (by exact_mod_cast hDpos i) (hd i)
    have hD : H ^ β i / cS ≤ ((D i : ℤ) : ℝ) := by exact_mod_cast hDlow i
    have hDp : (0 : ℝ) < ((D i : ℤ) : ℝ) := by exact_mod_cast hDpos i
    refine h1.trans ?_
    rw [div_le_div_iff₀ hDp (hHe _)]
    rw [div_le_iff₀ (by linarith)] at hD
    nlinarith [abs_nonneg (x i : ℝ)]
  have hfac : ∀ o ∈ T, ((bS S (z o) : ℚ) : ℝ) ≤ g o := by
    intro o _
    cases o with
    | none =>
      simp only [g, Option.elim]
      have := bS_le S hS (z none)
      have : ((bS S (z none) : ℚ) : ℝ) ≤ |(z none : ℝ)| := by exact_mod_cast this
      linarith
    | some i =>
      simp only [g, Option.elim, hz]
      refine (hbx i).trans ?_
      have e1 : H ^ (1 + 3 * σ - β i) = H ^ (1 + 3 * σ) / H ^ β i := Real.rpow_sub hH0 _ _
      by_cases hi : i = il
      · rw [ite_eq_left hi, e1, hi]
        apply le_of_eq
        field_simp
      · rw [ite_eq_right hi, e1, mul_one, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (hHe _).le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hx i) (by linarith)
  have hone : ∀ o ∉ T, 1 ≤ g o := by
    intro o ho
    cases o with
    | none => exact absurd hnT ho
    | some i =>
      have hi : i ≠ il := fun e => ho (e ▸ hil)
      simp only [g, Option.elim]
      rw [ite_eq_right hi, mul_one]
      have : 1 ≤ H ^ (1 + 3 * σ - β i) := Real.one_le_rpow hH (by linarith [hβ1 i])
      nlinarith
  have hnn : ∀ o, 0 ≤ g o := by
    intro o
    cases o with
    | none => exact (hHe _).le
    | some i =>
      simp only [g, Option.elim]
      have : 0 ≤ (if i = il then |(x il : ℝ)| / H ^ (1 + 3 * σ) else 1) := by
        split
        · exact div_nonneg (abs_nonneg _) (hHe _).le
        · exact zero_le_one
      have := hHe (1 + 3 * σ - β i)
      positivity
  have step1 : ((∏ o ∈ T, bS S (z o) : ℚ) : ℝ) ≤ ∏ o ∈ T, g o := by
    rw [Rat.cast_prod]
    exact prod_le_prod₀ (fun o _ => by exact_mod_cast bS_nonneg S (z o)) hfac
  have step2 : ∏ o ∈ T, g o ≤ ∏ o, g o := by
    rw [← prod_sdiff (subset_univ T)]
    have : 1 ≤ ∏ o ∈ univ \ T, g o := by
      calc (1 : ℝ) = ∏ _o ∈ univ \ T, (1 : ℝ) := prod_const_one.symm
        _ ≤ ∏ o ∈ univ \ T, g o :=
          prod_le_prod₀ (fun _ _ => zero_le_one) (fun o ho => hone o (mem_sdiff.mp ho).2)
    have h0 : 0 ≤ ∏ o ∈ T, g o := prod_nonneg fun o _ => hnn o
    nlinarith
  have step3 : ∏ o, g o = cS ^ m * |(x il : ℝ)| * H ^ (3 * m * σ - Δ) := by
    rw [Fintype.prod_option]
    simp only [g, Option.elim]
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_ite_eq' univ il, ite_eq_left (mem_univ il), ← Real.rpow_sum_of_pos hH0]
    have hs : ∑ i, (1 + 3 * σ - β i) = 1 - Δ + 3 * m * σ := by
      have : ∑ i : Fin m, (1 + 3 * σ - β i) = ∑ i, (1 - β i) + ∑ _i : Fin m, 3 * σ := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => by ring
      rw [this, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hs]
    have e : H ^ (3 * σ) * H ^ (1 - Δ + 3 * m * σ) / H ^ (1 + 3 * σ) = H ^ (3 * m * σ - Δ) := by
      rw [← Real.rpow_add hH0, ← Real.rpow_sub hH0]
      congr 1
      ring
    rw [← e]
    ring
  calc _ ≤ ∏ o ∈ T, g o := step1
    _ ≤ ∏ o, g o := step2
    _ = _ := step3

/-- **Lemma `thinnr` at one scale**, with an explicit threshold. -/
theorem nr_at (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {m : ℕ} {Δ σ cS H L₀ : ℝ}
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hσΔ : σ ≤ Δ ^ 2 / (100 * (m + 1))) (hcS : 1 ≤ cS) (hH : 1 ≤ H)
    (β : Fin m → ℝ) (hβ : ∀ i, Δ ≤ β i) (hβ1 : ∀ i, β i ≤ 1) (hsum : ∑ i, (1 - β i) = 1 - Δ)
    (D : Fin m → ℕ) (hDlow : ∀ i, H ^ β i / cS ≤ D i) (hDpos : ∀ i, 0 < D i)
    (hb : ∀ i, bS S (D i : ℤ) = 1)
    (hL : ∀ L : ℝ, L₀ ≤ L → ∀ (α : Type) [DecidableEq α] (T : Finset α) (y : α → ℤ),
      T.card ≤ m + 1 → (∀ i ∈ T, y i ≠ 0) → ∑ i ∈ T, y i = 0 →
      (∀ J ⊆ T, J.Nonempty → J ≠ T → ∑ i ∈ J, y i ≠ 0) →
      ((∏ i ∈ T, bS S (y i) : ℚ) : ℝ) ≤ L ^ (1 - Δ / 8) →
      ∀ i ∈ T, ∀ j ∈ T, (ht ((y i : ℚ) / y j) : ℝ) ≤ L ^ (1 - Δ / 8 + Δ / 16))
    (t1 : L₀ ≤ H ^ Δ / cS) (t2 : 1 ≤ H ^ Δ / cS)
    (t3 : cS ^ m ≤ (H ^ Δ / cS) ^ (Δ / 8))
    (t4 : cS ^ (3 * σ / Δ) < (H ^ Δ / cS) ^ (Δ / 16 - 3 * σ / Δ)) :
    ∀ x : Fin m → ℤ, (∀ i, (D i : ℤ) ∣ x i) → (∀ i, |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) →
      (∑ i, x i) ≠ 0 → H ^ (3 * σ) < |((∑ i, x i : ℤ) : ℝ)| := by
  classical
  intro x hd hx hs
  by_contra hle
  push Not at hle
  have hH0 : 0 < H := by linarith
  have hHe : ∀ e : ℝ, 0 < H ^ e := fun e => Real.rpow_pos_of_pos hH0 e
  have hΔ1 : Δ ≤ 1 := by
    have : 0 ≤ ∑ i, (1 - β i) := sum_nonneg fun i _ => by linarith [hβ1 i]
    linarith
  have hm1 : (1 : ℝ) ≤ m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hσ2 : σ ≤ Δ ^ 2 / 100 := by
    have : Δ ^ 2 / (100 * (m + 1)) ≤ Δ ^ 2 / 100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have hσ1 : σ ≤ Δ / 100 := by nlinarith [mul_nonneg hΔ.le (sub_nonneg.mpr hΔ1)]
  let z : Option (Fin m) → ℤ := fun o => o.elim (-∑ i, x i) x
  have hz0 : z none ≠ 0 := by
    simp only [z, Option.elim]
    exact neg_ne_zero.mpr hs
  have hzs : ∑ o, z o = 0 := by
    rw [Fintype.sum_option]
    simp only [z, Option.elim]
    ring
  obtain ⟨T, hnT, hsT, hnz, hmin⟩ := minimal_through z hz0 hzs
  have hT' : (T.erase none).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have : ∑ o ∈ T, z o = z none := by rw [← add_sum_erase T z hnT, he, sum_empty, add_zero]
    exact hz0 (this ▸ hsT)
  obtain ⟨l, hl, hmax⟩ := exists_max_image (T.erase none) (fun o => |((z o : ℤ) : ℝ)|) hT'
  obtain ⟨il, rfl⟩ : ∃ il, l = some il := by
    cases l with
    | none => exact absurd rfl (mem_erase.mp hl).1
    | some il => exact ⟨il, rfl⟩
  have hil : some il ∈ T := mem_of_mem_erase hl
  set Y := |(x il : ℝ)| with hY
  set Y₀ := H ^ Δ / cS with hY₀
  -- Y ≥ D ≥ Y₀
  have hYD : ((D il : ℕ) : ℝ) ≤ Y := by
    obtain ⟨k, hk⟩ := hd il
    have hx0 : x il ≠ 0 := hnz (some il) hil
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hx0 hk
    rw [hY, hk]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith [Nat.cast_nonneg (α := ℝ) (D il)]
  have hY0Y : Y₀ ≤ Y := by
    refine le_trans ?_ ((hDlow il).trans hYD)
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hH (hβ il)) (by linarith)
  have hYpos : 0 < Y := by linarith
  have hYH : Y ≤ H ^ (2 : ℝ) :=
    (hx il).trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
  -- |z none| ≤ H^{3σ}
  have hzn : |(z none : ℝ)| ≤ H ^ (3 * σ) := by
    simp only [z, Option.elim]
    rw [Int.cast_neg, abs_neg]
    exact hle
  -- the product bound
  have hP := prod_bound S hS hcS hH β hβ1 hsum hσ.le D hDlow hDpos hb x hd hx z
    (fun i => rfl) hzn T hnT il hil
  have hP2 : cS ^ m * Y * H ^ (3 * m * σ - Δ) ≤ Y ^ (1 - Δ / 8) := by
    have a1 : H ^ (3 * m * σ - Δ) ≤ H ^ (-(Δ / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le hH ?_
      have : 3 * (m : ℝ) * σ ≤ Δ / 2 := by
        have h1 : σ * (100 * (m + 1)) ≤ Δ ^ 2 := by
          rw [le_div_iff₀ (by positivity)] at hσΔ
          linarith
        nlinarith [mul_nonneg hΔ.le (sub_nonneg.mpr hΔ1), Nat.cast_nonneg (α := ℝ) m]
      linarith
    have a2 : H ^ (-(Δ / 2)) ≤ Y ^ (-(Δ / 4)) := by
      rw [Real.rpow_neg hH0.le, Real.rpow_neg hYpos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hYpos _) ?_
      calc Y ^ (Δ / 4) ≤ (H ^ (2 : ℝ)) ^ (Δ / 4) :=
            Real.rpow_le_rpow hYpos.le hYH (by linarith)
        _ = H ^ (Δ / 2) := by
            rw [← Real.rpow_mul hH0.le]
            congr 1
            ring
    have a3 : cS ^ m ≤ Y ^ (Δ / 8) :=
      t3.trans (Real.rpow_le_rpow (by linarith) hY0Y (by linarith))
    calc cS ^ m * Y * H ^ (3 * m * σ - Δ) ≤ Y ^ (Δ / 8) * Y * Y ^ (-(Δ / 4)) := by
          have : 0 ≤ cS ^ m * Y := by positivity
          calc cS ^ m * Y * H ^ (3 * m * σ - Δ) ≤ cS ^ m * Y * Y ^ (-(Δ / 4)) :=
                mul_le_mul_of_nonneg_left (a1.trans a2) this
            _ ≤ Y ^ (Δ / 8) * Y * Y ^ (-(Δ / 4)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a3 hYpos.le)
                  (Real.rpow_pos_of_pos hYpos _).le
      _ = Y ^ (1 - Δ / 8) := by
          rw [show Y ^ (Δ / 8) * Y = Y ^ (Δ / 8 + 1) by rw [Real.rpow_add hYpos, Real.rpow_one],
            ← Real.rpow_add hYpos]
          congr 1
          ring
  have hcard : T.card ≤ m + 1 := by
    have := card_le_univ T
    rwa [Fintype.card_option, Fintype.card_fin] at this
  have hev := hL Y (t1.trans hY0Y) (Option (Fin m)) T z hcard hnz hsT hmin (hP.trans hP2)
    (some il) hil none hnT
  -- the lower bound for the height
  have hlow : Y / H ^ (3 * σ) ≤ (ht ((z (some il) : ℚ) / z none) : ℝ) := by
    refine le_trans ?_ (abs_le_ht _)
    have hzn0 : (0 : ℝ) < |(z none : ℝ)| := abs_pos.mpr (by exact_mod_cast hz0)
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hzn0 hzn
  -- H^{3σ} ≤ (c_S Y)^{3σ/Δ}
  have hHY : H ^ (3 * σ) ≤ (cS * Y) ^ (3 * σ / Δ) := by
    have h1 : H ^ Δ ≤ cS * Y := by
      rw [hY₀, div_le_iff₀ (by linarith)] at hY0Y
      linarith
    calc H ^ (3 * σ) = (H ^ Δ) ^ (3 * σ / Δ) := by
          rw [← Real.rpow_mul hH0.le]
          congr 1
          field_simp
      _ ≤ (cS * Y) ^ (3 * σ / Δ) :=
          Real.rpow_le_rpow (hHe _).le h1 (by positivity)
  set e := 3 * σ / Δ with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e < Δ / 16 := by
    rw [he, div_lt_iff₀ hΔ]
    nlinarith [mul_pos hΔ hΔ]
  -- combine
  have hc : Y / (cS ^ e * Y ^ e) ≤ Y ^ (1 - Δ / 16) := by
    have : Y / (cS * Y) ^ e ≤ Y / H ^ (3 * σ) :=
      div_le_div_of_nonneg_left hYpos.le (hHe _) hHY
    rw [Real.mul_rpow (by linarith) hYpos.le] at this
    have h2 := this.trans (hlow.trans hev)
    rwa [show 1 - Δ / 8 + Δ / 16 = 1 - Δ / 16 by ring] at h2
  have hce : 0 < cS ^ e * Y ^ e := by positivity
  rw [div_le_iff₀ hce] at hc
  have hsplit : Y = Y ^ (1 - Δ / 16 + e) * Y ^ (Δ / 16 - e) := by
    rw [← Real.rpow_add hYpos, show (1 - Δ / 16 + e) + (Δ / 16 - e) = (1 : ℝ) by ring,
      Real.rpow_one]
  have hY1 : Y ^ (1 - Δ / 16) * (cS ^ e * Y ^ e) = Y ^ (1 - Δ / 16 + e) * cS ^ e := by
    rw [Real.rpow_add hYpos]
    ring
  rw [hY1] at hc
  have hpos : 0 < Y ^ (1 - Δ / 16 + e) := Real.rpow_pos_of_pos hYpos _
  have hfin : Y ^ (Δ / 16 - e) ≤ cS ^ e := by
    have : Y ^ (1 - Δ / 16 + e) * Y ^ (Δ / 16 - e) ≤ Y ^ (1 - Δ / 16 + e) * cS ^ e := by
      rw [← hsplit]
      exact hc
    exact le_of_mul_le_mul_left this hpos
  have hlift : Y₀ ^ (Δ / 16 - e) ≤ Y ^ (Δ / 16 - e) :=
    Real.rpow_le_rpow (by linarith) hY0Y (by linarith)
  linarith

/-- **Lemma `thinnr`**, conditional on Lemma `ev` (`MinimalSumsHypothesis`). -/
theorem no_relations (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hev : MinimalSumsHypothesis S)
    {m : ℕ} {Δ σ cS : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) (hσΔ : σ ≤ Δ ^ 2 / (100 * (m + 1)))
    (hcS : 1 ≤ cS) (β : Fin m → ℝ) (hβ : ∀ i, Δ ≤ β i) (hβ1 : ∀ i, β i ≤ 1)
    (hsum : ∑ i, (1 - β i) = 1 - Δ) (D : ℝ → Fin m → ℕ)
    (hDlow : ∀ H, 1 ≤ H → ∀ i, H ^ β i / cS ≤ D H i) (hDpos : ∀ H i, 0 < D H i)
    (hb : ∀ H i, bS S (D H i : ℤ) = 1) :
    ∀ᶠ H in atTop, ∀ x : Fin m → ℤ, (∀ i, (D H i : ℤ) ∣ x i) →
      (∀ i, |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) →
      (∑ i, x i) ≠ 0 → H ^ (3 * σ) < |((∑ i, x i : ℤ) : ℝ)| := by
  have hΔ1 : Δ ≤ 1 := by
    have : 0 ≤ ∑ i, (1 - β i) := sum_nonneg fun i _ => by linarith [hβ1 i]
    linarith
  have hm1 : (1 : ℝ) ≤ m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have he1 : 3 * σ / Δ < Δ / 16 := by
    have hσ2 : σ ≤ Δ ^ 2 / 100 := by
      have : Δ ^ 2 / (100 * (m + 1)) ≤ Δ ^ 2 / 100 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    rw [div_lt_iff₀ hΔ]
    nlinarith [mul_pos hΔ hΔ]
  obtain ⟨L₀, hL⟩ := hev (1 - Δ / 8) (Δ / 16) (by linarith) (by linarith) (m + 1)
  have hY : Tendsto (fun H : ℝ => H ^ Δ / cS) atTop atTop :=
    (tendsto_rpow_atTop hΔ).atTop_div_const (by linarith)
  have e1 := hY.eventually_ge_atTop L₀
  have e2 := hY.eventually_ge_atTop 1
  have e3 := ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < Δ / 8)).comp hY).eventually_ge_atTop
    (cS ^ m)
  have e4 := ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < Δ / 16 - 3 * σ / Δ)).comp
    hY).eventually_gt_atTop (cS ^ (3 * σ / Δ))
  filter_upwards [e1, e2, e3, e4, eventually_ge_atTop 1] with H h1 h2 h3 h4 h5
  exact nr_at S hS hΔ hσ hσΔ hcS h5 β hβ hβ1 hsum (D H) (hDlow H h5) (hDpos H) (hb H)
    hL h1 h2 h3 h4

end

end CandidateI.Thin
