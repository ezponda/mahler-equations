import CandidateI.Thin.PhaseScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemmas `thinphase` and `thinpack` together, at the printed scales

Article I-R9, Sections `thinphasesec` and `thinpacksec` (`paper/thin.tex`).

* `small_eventually`: at the printed scales `G = ⌊(log H)²⌋`, `δ₀ = H^{-σ}`,
  `δ₁ = H^{-σ/2}`, the two conditions `small₁`, `small₂` that `CandidateI.Thin.packets`
  uses in place of "`H` larger than a threshold" hold for all large real `H`, and `G ≥ 1`.
  The only analytic input is `log H = o(H^{σ/8})` (`isLittleO_log_rpow_atTop`).
* `phases_packets`: the printed Lemma `thinphase` (via `box_eventually` for each family and
  `good`) followed by the printed Lemma `thinpack` (via `packets`), for all large real `H`.
  The hypotheses on the families are those that Lemma `thinfam` and the definition of
  `D(b)` provide (`β_{j,i} ≤ 1`, `Σ_i (1 − β_{j,i}) ≤ 1`, `H^{β_{j,i}}/c_S ≤ D_{j,i} ≤ H^{β_{j,i}}`),
  and (NR) at `H` for every family. The exceptional sets `E(n)` are hypotheses with the
  properties given by Lemma `thinfam`(iii): `|E(n)| ≤ 1`, `E(n) = ∅` for clean `n`, and every
  family `j ∉ E(n)` has a modulus `D_{j,i}` dividing `n` (`CandidateI.Thin.Families` constructs
  them from witnesses). The conclusion is that of `packets` (the printed (i)–(iii) in pairwise
  form, see the docstring of `CandidateI.Thin.Packets`), with `ℰ ⊂ [0, H] ∩ ℤ` and the printed
  density `|ℰ| ≥ c₀H/G`, `c₀ = 9/(672 q ⌈200πq/η⌉)`.
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Real Finset I4Contacto.Angles Filter

noncomputable section

/-- The printed scale `G = ⌊M²⌋`, `M = log H`. -/
def scaleG (H : ℝ) : ℕ := ⌊Real.log H ^ 2⌋₊

/-- Condition (NR) of the paper for one family `D_1, ..., D_m` at the scale `H`: no
`x ∈ ℤ^m` has `D_i ∣ x_i`, `|x_i| ≤ H^{1+3σ}` and `0 < |x_1 + ... + x_m| ≤ H^{3σ}`. This is
the hypothesis `NR` of `CandidateI.Thin.box` and the conclusion of `no_relations`. -/
def NRAt (σ H : ℝ) {m : ℕ} (D : Fin m → ℕ) : Prop :=
  ∀ x : Fin m → ℤ, (∀ i, (D i : ℤ) ∣ x i) → (∀ i, |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) →
    (∑ i, x i) ≠ 0 → H ^ (3 * σ) < |((∑ i, x i : ℤ) : ℝ)|

/-- The conditions `small₁`, `small₂` of `packets` at the printed scales hold for all large
`H`, and `G = ⌊(log H)²⌋ ≥ 1`. -/
theorem small_eventually (N L q : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ H : ℝ in atTop, 0 < scaleG H ∧
      2 * π * N * ((scaleG H : ℝ) * H ^ (-σ) + 2 * L * H ^ (-(σ / 2))) ≤ 1 ∧
      4 * q * (scaleG H : ℝ) * ((scaleG H : ℝ) * H ^ (-σ) + 2 * L * H ^ (-(σ / 2))) ≤ 1 := by
  have h1 : ∀ᶠ H : ℝ in atTop, Real.log H ≤ H ^ (σ / 8) := by
    have hb := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < σ / 8)).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hb, eventually_ge_atTop 0] with H hH hH0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hH0 _)] at hH
    exact (le_abs_self _).trans hH
  have h2 : ∀ᶠ H : ℝ in atTop, 1 ≤ Real.log H := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h3 := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < σ / 4)).eventually_ge_atTop
    (max (2 * π * N * (1 + 2 * L)) (4 * q * (1 + 2 * L)) + 1)
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with H hl hl1 ha hH1
  have hH0 : (0 : ℝ) ≤ H := by linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = H ^ (σ / 4) := ⟨_, rfl⟩
  rw [← hadef] at ha
  have ha1 : 1 ≤ a := by rw [hadef]; exact Real.one_le_rpow hH1 (by positivity)
  have ha0 : 0 < a := by linarith
  have e8 : (H ^ (σ / 8)) ^ 2 = a := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul hH0]
    congr 1
    push_cast
    ring
  have e1 : H ^ (-σ) = 1 / a ^ 4 := by
    rw [Real.rpow_neg hH0, hadef, ← Real.rpow_natCast, ← Real.rpow_mul hH0, one_div]
    congr 2
    push_cast
    ring
  have e2 : H ^ (-(σ / 2)) = 1 / a ^ 2 := by
    rw [Real.rpow_neg hH0, hadef, ← Real.rpow_natCast, ← Real.rpow_mul hH0, one_div]
    congr 2
    push_cast
    ring
  have hG1 : 0 < scaleG H := by
    unfold scaleG
    exact Nat.floor_pos.mpr (by nlinarith)
  have hGa : (scaleG H : ℝ) ≤ a := by
    unfold scaleG
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [← e8]
    exact pow_le_pow_left₀ (by linarith) hl 2
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (scaleG H : ℝ) := ⟨_, rfl⟩
  rw [← hxdef] at hGa ⊢
  have hx0 : 0 ≤ x := by rw [hxdef]; exact Nat.cast_nonneg _
  have hsum : x * (1 / a ^ 4) + 2 * L * (1 / a ^ 2) ≤ (1 + 2 * L) / a ^ 2 := by
    have k : x * (1 / a ^ 4) ≤ 1 / a ^ 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have k1 : x * a ^ 2 ≤ a * a ^ 2 := mul_le_mul_of_nonneg_right hGa (sq_nonneg a)
      have k2 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
      nlinarith
    have : (1 + 2 * L) / a ^ 2 = 1 / a ^ 2 + 2 * L * (1 / a ^ 2) := by ring
    linarith
  rw [e1, e2]
  have hm1 := le_max_left (2 * π * N * (1 + 2 * L)) (4 * q * (1 + 2 * L))
  have hm2 := le_max_right (2 * π * N * (1 + 2 * L)) (4 * q * (1 + 2 * L))
  have ha2 : a ≤ a ^ 2 := by nlinarith
  refine ⟨hG1, ?_, ?_⟩
  · calc 2 * π * N * (x * (1 / a ^ 4) + 2 * L * (1 / a ^ 2))
        ≤ 2 * π * N * ((1 + 2 * L) / a ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * π * N * (1 + 2 * L) / a ^ 2 := by ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
  · calc 4 * q * x * (x * (1 / a ^ 4) + 2 * L * (1 / a ^ 2))
        ≤ 4 * q * a * ((1 + 2 * L) / a ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGa (by positivity)) hsum
            (by positivity) (by positivity)
      _ = 4 * q * (1 + 2 * L) / a := by
          field_simp
      _ ≤ 1 := by
          rw [div_le_one ha0]
          linarith

/-- **Lemmas `thinphase` and `thinpack` at the printed scales.** For all large real `H`:
for families `D_{j,i}` (`j ≤ N`, `i ≤ m`) with exponents `β_{j,i}` as provided by Lemma
`thinfam` and satisfying (NR) at `H`, for a set `A` of integers `n ≤ 2JH` (the printed `𝒩`)
with a subset `Cl` (the clean ones) and exceptional sets `E(n)` as provided by Lemma
`thinfam`(iii), there is `ℰ ⊂ [0, H] ∩ ℤ` with `|ℰ| ≥ c₀H/G` and the packet properties of
Lemma `thinpack` for `𝒯_L = Sums A L` and `𝒯_L^cl = Sums Cl L`, `G = ⌊(log H)²⌋`. -/
theorem phases_packets {m N L q : ℕ} {σ η J cS : ℝ} (hσ : 0 < σ) (hN : 0 < N) (hq : 0 < q)
    (hη : 0 < η) (hη' : η < 1 / 10) (hNL : (400 * (4 * L + 1) * q / η) ^ 2 ≤ N)
    (hcS : 0 < cS) :
    ∀ᶠ H : ℝ in atTop, ∀ (D : Fin N → Fin m → ℕ) (β : Fin N → Fin m → ℝ),
      (∀ j i, β j i ≤ 1) → (∀ j, ∑ i, (1 - β j i) ≤ 1) → (∀ j i, 0 < D j i) →
      (∀ j i, H ^ β j i / cS ≤ D j i) → (∀ j i, (D j i : ℝ) ≤ H ^ β j i) →
      (∀ j, NRAt σ H (D j)) →
      ∀ (A Cl : Set ℕ), Cl ⊆ A → (∀ n ∈ A, (n : ℝ) ≤ 2 * J * H) →
      ∀ E : ℕ → Finset (Fin N), (∀ n, (E n).card ≤ 1) → (∀ n ∈ Cl, E n = ∅) →
      (∀ n ∈ A, ∀ j, j ∉ E n → ∃ i, D j i ∣ n) →
      ∃ P : Finset ℕ, (∀ j ∈ P, (j : ℝ) ≤ H) ∧
        9 / (672 * q * ⌈200 * π * q / η⌉₊) * H / scaleG H ≤ (P.card : ℝ) ∧
        ∀ j ∈ P, ∀ j' ∈ P, ∀ n ∈ Sums A L, ∀ n' ∈ Sums A L,
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
            (q : ℤ) ∣ (n : ℤ) - n' ∧ (n ∈ Sums Cl L → n' ∈ Sums Cl L → j + n = j' + n') := by
  have hJ := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < σ / 2)).eventually_ge_atTop
    (2 * J * cS)
  filter_upwards [box_eventually (m := m) hσ, small_eventually N L q hσ, hJ,
    eventually_gt_atTop 1] with H hbox hsmall hJH hH
  intro D β hβ1 hsum hDpos hDlow hDup hNR A Cl hCl hA E hE hEc hdiv
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hθ := fun j => hbox (D j) (β j) (hβ1 j) (hsum j) (hDup j) (hNR j)
    (1 / (3 * q * (scaleG H : ℝ)) - 1 / q)
  choose θ hθ0 hθi using hθ
  have near : ∀ j, circleDistance (θ j - (1 / (3 * q * (scaleG H : ℝ)) - 1 / q)) ≤ H ^ (-σ) :=
    fun j => (hθ0 j).le
  have good' : ∀ n ∈ A, ∀ j, j ∉ E n → circleDistance ((n : ℝ) * θ j) ≤ H ^ (-(σ / 2)) := by
    intro n hn j hj
    obtain ⟨i, hi⟩ := hdiv n hn j hj
    exact good hH hi (hDpos j i) (hA n hn) (hDlow j i) hcS (hθi j i).le hJH
  obtain ⟨P, hP1, hP2, hP3⟩ := packets (H := ⌊H⌋₊) hN hq hsmall.1 hη hη' hNL A Cl hCl E hE hEc
    θ near good' (Real.rpow_nonneg hH0 _) (Real.rpow_nonneg hH0 _) hsmall.2.1 hsmall.2.2
  refine ⟨P, fun j hj => ?_, ?_, hP3⟩
  · have h1 : (j : ℝ) ≤ (⌊H⌋₊ : ℝ) := by exact_mod_cast hP1 j hj
    exact h1.trans (Nat.floor_le hH0)
  · refine le_trans ?_ hP2
    have hG : (0 : ℝ) < scaleG H := by exact_mod_cast hsmall.1
    have hfl : H ≤ (⌊H⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one H).le
    have hc : (0 : ℝ) ≤ 9 / (672 * q * ⌈200 * π * q / η⌉₊) := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfl hc) hG.le

end

end CandidateI.Thin
