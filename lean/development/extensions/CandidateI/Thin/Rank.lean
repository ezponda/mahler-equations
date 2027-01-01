import CandidateI.Petridis

/-!
# Proposition `thinrank` (rank after compression), from Lemmas `thincomp` and `thinpet`

Article I-R9, Section `thinranksec` (`paper/thin.tex`).

Printed statement: for `H ≥ H₀` with (NR) for every family,
`R_d ≥ (1/k)|ℰ| C(t−r+d, d) C((k−1)r+d, d)^{1/k} ≥ c₁ (H/G) d^{t−r/k}`.

The printed proof uses only: `dim X₀ = |ℰ| C(t−r+d, d)` and `dim 𝒪^k X ≥ dim X · C((k−1)r+d, d)`
for `X ⊂ X₀` (Lemma `thincomp`(iii)), `dim 𝒪X₀ ≤ kR_d` (Lemma `thincomp`(ii)), the commutation of
the operators (Lemma `thincomp`(i)) and Lemma `thinpet`. `rank_after_compression` is this
deduction for an arbitrary finite family of pairwise commuting endomorphisms `B` of a vector
space `W` (the printed `𝒪` on `𝒲`), a subspace `X₀` and natural numbers `E` (`|ℰ|`), `b₁`
(`C(t−r+d, d)`), `b₂` (`C((k−1)r+d, d)`), `R` (`R_d`); the conclusions of Lemma `thincomp` are
its hypotheses. It uses `CandidateI.Petridis.lower_bound` (Lemma `thinpet` with the minimizer
constructed).

`rank_explicit` is the second printed inequality: from `|ℰ| ≥ c₀H/G` and
`C(a+d, d) ≥ d^a/a!`, with `a = t − r`, `b = (k−1)r`, the right side is
`c₀/(k a! (b!)^{1/k}) · (H/G) · d^{a + b/k}`, and `exponent_eq` checks `a + b/k = t − r/k`.
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Module CandidateI.Petridis

/-- **Proposition `thinrank`, first inequality**, from Lemma `thincomp`(ii), (iii) and
Lemma `thinpet`: `E b₁ b₂^{1/k} ≤ k R`, i.e. `R ≥ (1/k) E b₁ b₂^{1/k}`. -/
theorem rank_after_compression {𝕜 W ι : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]
    [Finite ι] (B : ι → Module.End 𝕜 W) (commB : ∀ i j, Commute (B i) (B j))
    (X₀ : Submodule 𝕜 W) [FiniteDimensional 𝕜 X₀] {k E b₁ b₂ R : ℕ} (hk : 0 < k)
    (hpos : 0 < E * b₁) (hdim : finrank 𝕜 X₀ = E * b₁)
    (hii : finrank 𝕜 (act B X₀) ≤ k * R)
    (hiii : ∀ X ≤ X₀, finrank 𝕜 X * b₂ ≤ finrank 𝕜 ((act B)^[k] X)) :
    ((E * b₁ : ℕ) : ℝ) * (b₂ : ℝ) ^ (1 / (k : ℝ)) ≤ ((k * R : ℕ) : ℝ) := by
  have hX₀ : X₀ ≠ ⊥ := by
    intro h
    have : finrank 𝕜 X₀ = 0 := by rw [h]; exact finrank_bot 𝕜 W
    omega
  have h := lower_bound B commB hX₀ (D := (b₂ : ℚ)) k (fun X' hX' _ => by
    have := hiii X' hX'
    rw [mul_comm] at this
    exact_mod_cast this)
  rw [hdim] at h
  have hii' : ((finrank 𝕜 (act B X₀) : ℚ)) ^ k ≤ ((k * R : ℕ) : ℚ) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hii) k
  have hQ : (b₂ : ℚ) * ((E * b₁ : ℕ) : ℚ) ^ k ≤ ((k * R : ℕ) : ℚ) ^ k := h.trans hii'
  have hR : (b₂ : ℝ) * ((E * b₁ : ℕ) : ℝ) ^ k ≤ ((k * R : ℕ) : ℝ) ^ k := by exact_mod_cast hQ
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hroot : ((b₂ : ℝ) ^ (1 / (k : ℝ))) ^ k = b₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hkR,
      Real.rpow_one]
  have ha : 0 ≤ ((E * b₁ : ℕ) : ℝ) * (b₂ : ℝ) ^ (1 / (k : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← pow_le_pow_iff_left₀ ha (Nat.cast_nonneg _) hk.ne', mul_pow, hroot]
  linarith

/-- `C(a + d, d) ≥ d^a / a!`. -/
theorem choose_lower (a d : ℕ) : (d : ℝ) ^ a / a.factorial ≤ ((a + d).choose d : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) a (a + d)
  rw [Nat.choose_symm_add] at h
  refine le_trans ?_ h
  have e : a + d + 1 - a = d + 1 := by omega
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) a

/-- **Proposition `thinrank`, second inequality**: if `E ≥ c₀ H/G` then
`(1/k) E C(a+d, d) C(b+d, d)^{1/k} ≥ c₀/(k a! (b!)^{1/k}) · (H/G) · d^{a + b/k}`. -/
theorem rank_explicit {k a b d : ℕ} (hk : 0 < k) (hd : 0 < d) {E c₀ H G : ℝ} (hc₀ : 0 ≤ c₀)
    (hH : 0 ≤ H) (hG : 0 < G) (hE : c₀ * H / G ≤ E) :
    c₀ / (k * a.factorial * (b.factorial : ℝ) ^ (1 / (k : ℝ))) * (H / G) *
        (d : ℝ) ^ ((a : ℝ) + b / k) ≤
      1 / k * E * ((a + d).choose d : ℝ) * (((b + d).choose d : ℝ)) ^ (1 / (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfa : (0 : ℝ) < a.factorial := by exact_mod_cast a.factorial_pos
  have hfb : (0 : ℝ) < b.factorial := by exact_mod_cast b.factorial_pos
  have hfbk : (0 : ℝ) < (b.factorial : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hfb _
  have h1 := choose_lower a d
  have h2 : ((d : ℝ) ^ b / b.factorial) ^ (1 / (k : ℝ)) ≤
      (((b + d).choose d : ℝ)) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (choose_lower b d) (by positivity)
  rw [Real.div_rpow (by positivity) hfb.le, ← Real.rpow_natCast, ← Real.rpow_mul hdR.le] at h2
  have hsplit : (d : ℝ) ^ ((a : ℝ) + b / k) = (d : ℝ) ^ a * (d : ℝ) ^ ((b : ℝ) * (1 / k)) := by
    rw [Real.rpow_add hdR, Real.rpow_natCast]
    congr 2
    ring
  rw [hsplit]
  have hE0 : 0 ≤ c₀ * H / G := by positivity
  have key : c₀ / (k * a.factorial * (b.factorial : ℝ) ^ (1 / (k : ℝ))) * (H / G) *
      ((d : ℝ) ^ a * (d : ℝ) ^ ((b : ℝ) * (1 / k))) =
      1 / k * (c₀ * H / G) * ((d : ℝ) ^ a / a.factorial) *
        ((d : ℝ) ^ ((b : ℝ) * (1 / k)) / (b.factorial : ℝ) ^ (1 / (k : ℝ))) := by
    field_simp
  rw [key]
  have hA : 0 ≤ (d : ℝ) ^ a / a.factorial := by positivity
  have hB : 0 ≤ (d : ℝ) ^ ((b : ℝ) * (1 / k)) / (b.factorial : ℝ) ^ (1 / (k : ℝ)) := by
    positivity
  have hk1 : (0 : ℝ) ≤ 1 / k := by positivity
  calc 1 / k * (c₀ * H / G) * ((d : ℝ) ^ a / a.factorial) *
        ((d : ℝ) ^ ((b : ℝ) * (1 / k)) / (b.factorial : ℝ) ^ (1 / (k : ℝ)))
      ≤ 1 / k * E * ((d : ℝ) ^ a / a.factorial) *
        ((d : ℝ) ^ ((b : ℝ) * (1 / k)) / (b.factorial : ℝ) ^ (1 / (k : ℝ))) := by
        gcongr
    _ ≤ 1 / k * E * ((a + d).choose d : ℝ) *
        ((d : ℝ) ^ ((b : ℝ) * (1 / k)) / (b.factorial : ℝ) ^ (1 / (k : ℝ))) := by
        have : 0 ≤ E := hE0.trans hE
        gcongr
    _ ≤ 1 / k * E * ((a + d).choose d : ℝ) * (((b + d).choose d : ℝ)) ^ (1 / (k : ℝ)) := by
        have : 0 ≤ E := hE0.trans hE
        gcongr

/-- The exponent: `(t − r) + (k − 1)r/k = t − r/k` for `r ≤ t`, `k ≥ 1`. -/
theorem exponent_eq {t r k : ℕ} (hrt : r ≤ t) (hk : 0 < k) :
    (((t - r : ℕ) : ℝ) + (((k - 1) * r : ℕ) : ℝ) / k) = (t : ℝ) - r / k := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_sub hrt, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
  field_simp
  ring

/-- **Proposition `thinrank`**, both inequalities chained: from the conclusions of Lemma
`thincomp` (with `b₁ = C(t−r+d, d)`, `b₂ = C((k−1)r+d, d)`) and `|ℰ| ≥ c₀H/G`,
`R_d ≥ c₁ (H/G) d^{t − r/k}` with `c₁ = c₀/(k (t−r)! ((k−1)r)!^{1/k})`. -/
theorem rank_chain {𝕜 W ι : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] [Finite ι]
    (B : ι → Module.End 𝕜 W) (commB : ∀ i j, Commute (B i) (B j))
    (X₀ : Submodule 𝕜 W) [FiniteDimensional 𝕜 X₀] {k t r d E R : ℕ} (hk : 0 < k) (hrt : r ≤ t)
    (hd : 0 < d) (hE0 : 0 < E) (hdim : finrank 𝕜 X₀ = E * (t - r + d).choose d)
    (hii : finrank 𝕜 (act B X₀) ≤ k * R)
    (hiii : ∀ X ≤ X₀, finrank 𝕜 X * ((k - 1) * r + d).choose d ≤ finrank 𝕜 ((act B)^[k] X))
    {c₀ H G : ℝ} (hc₀ : 0 ≤ c₀) (hH : 0 ≤ H) (hG : 0 < G) (hE : c₀ * H / G ≤ E) :
    c₀ / (k * (t - r).factorial * (((k - 1) * r).factorial : ℝ) ^ (1 / (k : ℝ))) * (H / G) *
        (d : ℝ) ^ ((t : ℝ) - r / k) ≤ R := by
  have hpos : 0 < E * (t - r + d).choose d := Nat.mul_pos hE0 (Nat.choose_pos (by omega))
  have h1 := rank_after_compression B commB X₀ hk hpos hdim hii hiii
  have h2 := rank_explicit (k := k) (a := t - r) (b := (k - 1) * r) hk hd hc₀ hH hG hE
  rw [exponent_eq hrt hk] at h2
  refine le_trans h2 ?_
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast at h1
  rw [show 1 / (k : ℝ) * E * ((t - r + d).choose d : ℝ) *
      (((k - 1) * r + d).choose d : ℝ) ^ (1 / (k : ℝ)) =
      E * ((t - r + d).choose d : ℝ) * (((k - 1) * r + d).choose d : ℝ) ^ (1 / (k : ℝ)) / k by
    ring, div_le_iff₀ hkR, mul_comm (R : ℝ)]
  exact h1

end CandidateI.Thin
