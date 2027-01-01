import CandidateI.Thin.Phases
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma `thinphase` at the printed scales

Article I-R9, Lemma `thinphase` (`paper/thin.tex`). For one family with moduli
`D_1, ..., D_m ≥ 1` and exponents `β_i ≤ 1`, `Σ_i (1 − β_i) ≤ 1`, `D_i ≤ H^{β_i}`,
condition (NR) at `H` is
  no `x ∈ ℤ^m` has `D_i ∣ x_i`, `|x_i| ≤ H^{1+3σ}` and `0 < |x_1 + ... + x_m| ≤ H^{3σ}`.
`box` applies `CandidateI.Thin.phases_box` to the index set `Option (Fin m)` (the extra
index carries `D = 1` and the shift `θ₀`), with the printed choices
`w = ⌈1/σ⌉ + m + 2`, `Q₀ = ⌈H^{2σ}⌉`, `Q_i = ⌈H^{1−β_i+2σ}⌉`. Its conclusion is the
printed box: `‖θ − θ₀‖ < H^{-σ}` and `‖D_i θ‖ < H^{β_i−1−σ}`. The printed "for all
sufficiently large `H`" is replaced by the two inequalities used (`hw`, `hbig`); `large`
shows that both hold for all large `H`.

`good` is the last paragraph of the printed proof: if `D_i ∣ n`, `n ≤ 2JH` and
`H^{β_i}/c_S ≤ D_i`, then `‖nθ‖ ≤ 2Jc_S H^{-σ} ≤ H^{-σ/2}` once `2Jc_S ≤ H^{σ/2}`.
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Real Finset I4Contacto.Angles Filter

noncomputable section

/-- The printed weight `w = ⌈1/σ⌉ + m + 2`. -/
def weight (σ : ℝ) (m : ℕ) : ℕ := ⌈1 / σ⌉₊ + m + 2

theorem weight_ge {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    1 + (m + 2) * σ ≤ (weight σ m : ℝ) * σ := by
  unfold weight
  push_cast
  have h := Nat.le_ceil (1 / σ)
  have : 1 / σ * σ = 1 := by field_simp
  nlinarith

/-- **Lemma `thinphase`, the box**, at the printed scales. -/
theorem box {m : ℕ} {σ H : ℝ} (hσ : 0 < σ) (hH : 1 < H)
    (D : Fin m → ℕ) (β : Fin m → ℝ) (hβ1 : ∀ i, β i ≤ 1) (hsum : ∑ i, (1 - β i) ≤ 1)
    (hD : ∀ i, (D i : ℝ) ≤ H ^ β i)
    (NR : ∀ x : Fin m → ℤ, (∀ i, (D i : ℤ) ∣ x i) → (∀ i, |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) →
      (∑ i, x i) ≠ 0 → H ^ (3 * σ) < |((∑ i, x i : ℤ) : ℝ)|)
    (hw : (weight σ m : ℝ) ≤ H ^ σ)
    (hbig : (2 * (weight σ m : ℝ)) ^ (m + 1) < H ^ (1 + 2 * σ)) (θ₀ : ℝ) :
    ∃ θ : ℝ, circleDistance (θ - θ₀) < H ^ (-σ) ∧
      ∀ i, circleDistance ((D i : ℝ) * θ) < H ^ (β i - 1 - σ) := by
  classical
  set w := weight σ m with hwdef
  have hH0 : 0 < H := by linarith
  have hw1 : (1 : ℝ) ≤ w := by
    rw [hwdef]
    unfold weight
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / σ⌉₊, Nat.cast_nonneg (α := ℝ) m]
  let e : Option (Fin m) → ℝ := fun o => o.elim (2 * σ) (fun i => 1 - β i + 2 * σ)
  let Q : Option (Fin m) → ℕ := fun o => ⌈H ^ e o⌉₊
  let Dz : Option (Fin m) → ℤ := fun o => o.elim 1 (fun i => (D i : ℤ))
  let th : Option (Fin m) → ℝ := fun o => o.elim θ₀ (fun _ => 0)
  let ρ : Option (Fin m) → ℝ := fun o => o.elim (H ^ (-σ)) (fun i => H ^ (β i - 1 - σ))
  have he : ∀ o, 0 ≤ e o := by
    intro o
    cases o with
    | none => simp only [e, Option.elim]; linarith
    | some i => simp only [e, Option.elim]; linarith [hβ1 i]
  have hy1 : ∀ o, 1 ≤ H ^ e o := fun o => Real.one_le_rpow hH.le (he o)
  have hQge : ∀ o, H ^ e o ≤ (Q o : ℝ) := fun o => Nat.le_ceil _
  have hQpos : ∀ o, 0 < Q o := fun o => by
    have : (0 : ℝ) < Q o := lt_of_lt_of_le (by linarith [hy1 o]) (hQge o)
    exact_mod_cast this
  have hQle : ∀ o, (Q o : ℝ) - 1 ≤ H ^ e o := fun o => by
    have := Nat.ceil_lt_add_one (le_trans zero_le_one (hy1 o))
    linarith
  have hρpos : ∀ o, 0 < ρ o := by
    intro o
    cases o with
    | none => exact Real.rpow_pos_of_pos hH0 _
    | some i => exact Real.rpow_pos_of_pos hH0 _
  have hyρ : ∀ o, H ^ e o * ρ o = H ^ σ := by
    intro o
    cases o with
    | none =>
      simp only [e, ρ, Option.elim]
      rw [← Real.rpow_add hH0]
      congr 1
      ring
    | some i =>
      simp only [e, ρ, Option.elim]
      rw [← Real.rpow_add hH0]
      congr 1
      ring
  -- `w (Q_o − 1) ≤ w H^{e_o}` as reals
  have hwQ : ∀ o, (((w * (Q o - 1) : ℕ) : ℝ)) ≤ w * H ^ e o := by
    intro o
    have h1 : (((Q o - 1 : ℕ)) : ℝ) = (Q o : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hQpos o; omega)]
      simp
    rw [Nat.cast_mul, h1]
    exact mul_le_mul_of_nonneg_left (hQle o) (by positivity)
  -- the no-relation hypothesis of `phases_box`
  have NR' : ∀ h : Option (Fin m) → ℤ, (∀ o, |h o| ≤ ((w * (Q o - 1) : ℕ) : ℤ)) →
      ∑ o, h o * Dz o = 0 → ∑ o, (h o : ℝ) * th o = 0 := by
    intro h hb hs
    rw [Fintype.sum_option] at hs ⊢
    simp only [Dz, th, Option.elim, mul_one, mul_zero, sum_const_zero, add_zero] at hs ⊢
    suffices h0 : h none = 0 by rw [h0]; simp
    by_contra hne
    have hx := NR (fun i => h (some i) * D i) (fun i => Dvd.intro_left _ rfl)
      (by
        intro i
        have hb' : |((h (some i) : ℤ) : ℝ)| ≤ w * H ^ e (some i) := by
          have := hb (some i)
          have : |((h (some i) : ℤ) : ℝ)| ≤ (((w * (Q (some i) - 1) : ℕ) : ℤ) : ℝ) := by
            exact_mod_cast this
          exact this.trans (by exact_mod_cast hwQ (some i))
        push_cast
        rw [abs_mul, Nat.abs_cast]
        calc |((h (some i) : ℤ) : ℝ)| * (D i : ℝ) ≤ (w * H ^ e (some i)) * H ^ β i :=
              mul_le_mul hb' (hD i) (Nat.cast_nonneg _) (by positivity)
          _ = w * H ^ (1 + 2 * σ) := by
              rw [mul_assoc, ← Real.rpow_add hH0]
              simp only [e, Option.elim]
              congr 2
              ring
          _ ≤ H ^ σ * H ^ (1 + 2 * σ) :=
              mul_le_mul_of_nonneg_right hw (by positivity)
          _ = H ^ (1 + 3 * σ) := by
              rw [← Real.rpow_add hH0]
              congr 1
              ring)
      (by
        have : ∑ i, h (some i) * (D i : ℤ) = -h none := by linarith
        rw [this]
        exact neg_ne_zero.mpr hne)
    have e1 : ∑ i, h (some i) * (D i : ℤ) = -h none := by linarith
    rw [e1, Int.cast_neg, abs_neg] at hx
    have hb0 : |((h none : ℤ) : ℝ)| ≤ w * H ^ (2 * σ) := by
      have := hb none
      have : |((h none : ℤ) : ℝ)| ≤ (((w * (Q none - 1) : ℕ) : ℤ) : ℝ) := by exact_mod_cast this
      exact this.trans (by exact_mod_cast hwQ none)
    have : (w : ℝ) * H ^ (2 * σ) ≤ H ^ (3 * σ) := by
      calc (w : ℝ) * H ^ (2 * σ) ≤ H ^ σ * H ^ (2 * σ) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ (3 * σ) := by
            rw [← Real.rpow_add hH0]
            congr 1
            ring
    linarith
  -- the size condition of `phases_box`
  have hbig' : ∀ o, ∏ j, ((w * (Q j - 1) + 1 : ℕ) : ℝ) < (2 * Q o * ρ o) ^ (2 * w) := by
    intro o
    have hl : ∏ j, ((w * (Q j - 1) + 1 : ℕ) : ℝ) ≤ (2 * w) ^ (m + 1) * H ^ (1 + 2 * (m + 1) * σ) := by
      have h1 : ∀ j, ((w * (Q j - 1) + 1 : ℕ) : ℝ) ≤ 2 * w * H ^ e j := by
        intro j
        have := hwQ j
        have : (1 : ℝ) ≤ w * H ^ e j := by nlinarith [hy1 j]
        push_cast at *
        linarith
      calc ∏ j, ((w * (Q j - 1) + 1 : ℕ) : ℝ) ≤ ∏ j, (2 * w * H ^ e j) :=
            prod_le_prod₀ (fun j _ => by positivity) (fun j _ => h1 j)
        _ = (2 * w) ^ (m + 1) * H ^ (∑ j, e j) := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_option, Fintype.card_fin,
              Real.rpow_sum_of_pos hH0]
        _ ≤ (2 * w) ^ (m + 1) * H ^ (1 + 2 * (m + 1) * σ) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH.le ?_)
              (by positivity)
            rw [Fintype.sum_option]
            simp only [e, Option.elim]
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith
    have hr : H ^ (2 * (w : ℝ) * σ) ≤ (2 * Q o * ρ o) ^ (2 * w) := by
      have h2 : H ^ σ ≤ 2 * Q o * ρ o := by
        rw [← hyρ o]
        have := mul_le_mul_of_nonneg_right (hQge o) (hρpos o).le
        nlinarith [Real.rpow_pos_of_pos hH0 (e o), hρpos o]
      calc H ^ (2 * (w : ℝ) * σ) = (H ^ σ) ^ (2 * w) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
            congr 1
            push_cast
            ring
        _ ≤ (2 * Q o * ρ o) ^ (2 * w) :=
            pow_le_pow_left₀ (by positivity) h2 _
    have hexp : H ^ (2 + 2 * (m + 2) * σ) ≤ H ^ (2 * (w : ℝ) * σ) := by
      refine Real.rpow_le_rpow_of_exponent_le hH.le ?_
      have := weight_ge hσ m
      rw [← hwdef] at this
      linarith
    have hsplit : H ^ (2 + 2 * (m + 2) * σ) = H ^ (1 + 2 * σ) * H ^ (1 + 2 * (m + 1) * σ) := by
      rw [← Real.rpow_add hH0]
      congr 1
      ring
    have hpos : 0 < H ^ (1 + 2 * (m + 1) * σ) := Real.rpow_pos_of_pos hH0 _
    have : (2 * (w : ℝ)) ^ (m + 1) * H ^ (1 + 2 * (m + 1) * σ) <
        H ^ (1 + 2 * σ) * H ^ (1 + 2 * (m + 1) * σ) :=
      mul_lt_mul_of_pos_right hbig hpos
    linarith
  set P : ℕ := (∑ o, ((w * (Q o - 1) : ℕ) : ℤ) * |Dz o|).toNat + 1 with hP
  obtain ⟨k, -, hk⟩ := phases_box Q hQpos Dz th w (P := P) (by omega)
    (by rw [hP]; push_cast; omega) NR' ρ hρpos hbig'
  refine ⟨(k : ℝ) / P, ?_, fun i => ?_⟩
  · have := hk none
    simpa [Dz, th, ρ] using this
  · have := hk (some i)
    simpa [Dz, th, ρ] using this

/-- Both size conditions of `box` hold for all large `H`. -/
theorem large {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    ∀ᶠ H in atTop, (weight σ m : ℝ) ≤ H ^ σ ∧
      (2 * (weight σ m : ℝ)) ^ (m + 1) < H ^ (1 + 2 * σ) := by
  have h1 := (tendsto_rpow_atTop hσ).eventually_ge_atTop (weight σ m : ℝ)
  have h2 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + 2 * σ)).eventually_gt_atTop
    ((2 * (weight σ m : ℝ)) ^ (m + 1))
  exact h1.and h2

/-- **Lemma `thinphase`, the box, for all large `H`**: the printed quantifier order
("for all sufficiently large `H`, whenever the family satisfies (NR) at `H`"). -/
theorem box_eventually {m : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ H in atTop, ∀ (D : Fin m → ℕ) (β : Fin m → ℝ), (∀ i, β i ≤ 1) → ∑ i, (1 - β i) ≤ 1 →
      (∀ i, (D i : ℝ) ≤ H ^ β i) →
      (∀ x : Fin m → ℤ, (∀ i, (D i : ℤ) ∣ x i) → (∀ i, |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) →
        (∑ i, x i) ≠ 0 → H ^ (3 * σ) < |((∑ i, x i : ℤ) : ℝ)|) →
      ∀ θ₀ : ℝ, ∃ θ : ℝ, circleDistance (θ - θ₀) < H ^ (-σ) ∧
        ∀ i, circleDistance ((D i : ℝ) * θ) < H ^ (β i - 1 - σ) := by
  filter_upwards [large hσ m, eventually_gt_atTop 1] with H hH h1
  intro D β hβ1 hsum hD NR θ₀
  exact box hσ h1 D β hβ1 hsum hD NR hH.1 hH.2 θ₀

/-- The last paragraph of the printed proof of Lemma `thinphase`. -/
theorem good {σ H cS J β : ℝ} (hH : 1 < H) {D n : ℕ} (hDn : D ∣ n) (hD : 0 < D)
    (hn : (n : ℝ) ≤ 2 * J * H) (hDlow : H ^ β / cS ≤ D) (hcS : 0 < cS) {θ : ℝ}
    (hθ : circleDistance ((D : ℝ) * θ) ≤ H ^ (β - 1 - σ))
    (hJ : 2 * J * cS ≤ H ^ (σ / 2)) :
    circleDistance ((n : ℝ) * θ) ≤ H ^ (-(σ / 2)) := by
  have hH0 : 0 < H := by linarith
  obtain ⟨n', rfl⟩ := hDn
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have e : (((D * n' : ℕ)) : ℝ) * θ = ((n' : ℤ) : ℝ) * ((D : ℝ) * θ) := by push_cast; ring
  rw [e]
  refine (cd_int_mul _ _).trans ?_
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hn' : (n' : ℝ) ≤ 2 * J * H * cS / H ^ β := by
    have h1 : (D : ℝ) * n' ≤ 2 * J * H := by exact_mod_cast hn
    have hb : 0 < H ^ β := Real.rpow_pos_of_pos hH0 _
    rw [div_le_iff₀ hcS] at hDlow
    rw [le_div_iff₀ hb]
    have : (n' : ℝ) * H ^ β ≤ (n' : ℝ) * (D * cS) :=
      mul_le_mul_of_nonneg_left hDlow (Nat.cast_nonneg _)
    nlinarith
  have hpow : 2 * J * H * cS / H ^ β * H ^ (β - 1 - σ) = 2 * J * cS * H ^ (-σ) := by
    have hb : 0 < H ^ β := Real.rpow_pos_of_pos hH0 _
    have e1 : H ^ (β - 1 - σ) = H ^ β * H ^ (-σ) / H := by
      rw [Real.rpow_sub hH0, Real.rpow_sub hH0, Real.rpow_one, Real.rpow_neg hH0.le]
      field_simp
    rw [e1]
    field_simp
  calc (n' : ℝ) * circleDistance ((D : ℝ) * θ) ≤ (2 * J * H * cS / H ^ β) * H ^ (β - 1 - σ) :=
        mul_le_mul hn' hθ (cd_nonneg _) (le_trans (Nat.cast_nonneg _) hn')
    _ = 2 * J * cS * H ^ (-σ) := hpow
    _ ≤ H ^ (σ / 2) * H ^ (-σ) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = H ^ (-(σ / 2)) := by
        rw [← Real.rpow_add hH0]
        congr 1
        ring

end

end CandidateI.Thin
