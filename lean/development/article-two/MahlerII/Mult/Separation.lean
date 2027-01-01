/-
Lemma A.5 `mult:separation` (mult.tex 347–393): all numerical steps.

Formalized without assumptions:
* `stable_scale`: among `n+2` scales a nonincreasing dimension with values `≤ n` is constant at
  two consecutive scales (mult.tex 361–364);
* `choose_ratio_lower`: `4 C(m − n b + d, d) ≥ 3 C(m + d, d)` for `m = 8n² b`, `d ≤ n`
  (the `(1 − n/c)^n ≥ 3/4` step, mult.tex 370–376);
* `choose_ratio_upper`: `C(m + a, a) m^{d−a} ≤ n! C(m + d, d)` for `a ≤ d ≤ n` (mult.tex 389–390).
Proved modulo the Hilbert-function inequalities of Lemma A.4 (`HilbertComparison`,
`UnionComparison` in Assumptions.lean):
* `union_impossible`: the case `d = n − r` is impossible (mult.tex 378–383);
* `separation_degree`: `deg E · T^{r−s} ≤ K* deg V` (mult.tex 384–392).
Not formalized: the geometry producing the components and Hilbert-function identities.
-/
import MahlerII.Mult.Descent
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic

namespace MahlerII.Mult

open MahlerII.Assumptions

/-- Pigeonhole on scales (mult.tex 361–364). -/
lemma stable_scale (n : ℕ) (dim : ℕ → ℕ) (hanti : ∀ k, dim (k + 1) ≤ dim k) (h0 : dim 0 ≤ n) :
    ∃ k, k ≤ n ∧ dim (k + 1) = dim k := by
  by_contra h
  push_neg at h
  have : ∀ k, k ≤ n + 1 → dim k + k ≤ dim 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have h1 := hanti k
      have h2 := h k (by omega)
      omega
  have := this (n + 1) le_rfl
  omega

/-- Monotonicity of `C(x + d, d) / x^d`: `C(x+d,d) m^d ≥ C(m+d,d) x^d` for `x ≤ m`. -/
lemma choose_mul_pow_le (x m : ℕ) (hxm : x ≤ m) (d : ℕ) :
    Nat.choose (m + d) d * x ^ d ≤ Nat.choose (x + d) d * m ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e1 := Nat.add_one_mul_choose_eq (x + d) d
    have e2 := Nat.add_one_mul_choose_eq (m + d) d
    have hlin : (m + d + 1) * x ≤ (x + d + 1) * m := by nlinarith
    have key : (d + 1) * (Nat.choose (m + (d + 1)) (d + 1) * x ^ (d + 1))
        ≤ (d + 1) * (Nat.choose (x + (d + 1)) (d + 1) * m ^ (d + 1)) := by
      have r1 : (d + 1) * (Nat.choose (m + (d + 1)) (d + 1) * x ^ (d + 1))
          = ((m + d + 1) * x) * (Nat.choose (m + d) d * x ^ d) := by
        rw [show m + (d + 1) = (m + d) + 1 by ring]
        calc (d + 1) * (Nat.choose (m + d + 1) (d + 1) * x ^ (d + 1))
            = x * x ^ d * (Nat.choose (m + d + 1) (d + 1) * (d + 1)) := by ring
          _ = x * x ^ d * ((m + d + 1) * Nat.choose (m + d) d) := by rw [e2]
          _ = _ := by ring
      have r2 : (d + 1) * (Nat.choose (x + (d + 1)) (d + 1) * m ^ (d + 1))
          = ((x + d + 1) * m) * (Nat.choose (x + d) d * m ^ d) := by
        rw [show x + (d + 1) = (x + d) + 1 by ring]
        calc (d + 1) * (Nat.choose (x + d + 1) (d + 1) * m ^ (d + 1))
            = m * m ^ d * (Nat.choose (x + d + 1) (d + 1) * (d + 1)) := by ring
          _ = m * m ^ d * ((x + d + 1) * Nat.choose (x + d) d) := by rw [e1]
          _ = _ := by ring
      rw [r1, r2]
      exact Nat.mul_le_mul hlin ih
    exact Nat.le_of_mul_le_mul_left key (by omega)

/-- `4 C(m − n b + d, d) ≥ 3 C(m + d, d)` when `m = 8 n² b`, `d ≤ n`. -/
lemma choose_ratio_lower (n b d : ℕ) (hn : 1 ≤ n) (hd : d ≤ n) :
    3 * Nat.choose (8 * n ^ 2 * b + d) d ≤ 4 * Nat.choose (8 * n ^ 2 * b - n * b + d) d := by
  set m := 8 * n ^ 2 * b
  set x := m - n * b
  have hxm : x ≤ m := Nat.sub_le _ _
  have hmono := choose_mul_pow_le x m hxm d
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp [m, x]
  -- `x / m = (8n − 1)/(8n)`; Bernoulli in ℝ
  have hx : x = (8 * n - 1) * (n * b) := by
    simp only [x, m]; rw [Nat.sub_mul, one_mul]; ring_nf
  have hm : m = (8 * n) * (n * b) := by simp only [m]; ring
  have h : 3 * (8 * n) ^ d ≤ 4 * (8 * n - 1) ^ d := by
    have hR : (3 : ℝ) * (8 * n) ^ d ≤ 4 * ((8 * n : ℝ) - 1) ^ d := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0 : ℝ) < 8 * n := by positivity
      have hle1 : 1 / (8 * (n : ℝ)) ≤ 1 := by rw [div_le_one hpos]; linarith
      have hb' := one_add_mul_le_pow_of_sq_nonneg (a := -(1 / (8 * (n : ℝ))))
        (sq_nonneg _) (sq_nonneg _) (by linarith) d
      have hfac : ((8 * n : ℝ) - 1) ^ d = (8 * n : ℝ) ^ d * (1 + -(1 / (8 * (n : ℝ)))) ^ d := by
        rw [← mul_pow]; congr 1; field_simp; ring
      rw [hfac]
      have hd' : (d : ℝ) ≤ n := by exact_mod_cast hd
      have hfrac : (d : ℝ) * (1 / (8 * n)) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
      have hpow0 : (0 : ℝ) < (8 * n : ℝ) ^ d := by positivity
      nlinarith
    have c1 : ((3 * (8 * n) ^ d : ℕ) : ℝ) = 3 * (8 * n : ℝ) ^ d := by push_cast; ring
    have c2 : ((4 * (8 * n - 1) ^ d : ℕ) : ℝ) = 4 * ((8 * n : ℝ) - 1) ^ d := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]; push_cast; ring
    exact Nat.cast_le.1 (by rw [c1, c2]; exact hR)
  have hpow : 3 * m ^ d ≤ 4 * x ^ d := by
    rw [hx, hm, mul_pow (8 * n) (n * b), mul_pow (8 * n - 1) (n * b)]
    calc 3 * ((8 * n) ^ d * (n * b) ^ d) = (3 * (8 * n) ^ d) * (n * b) ^ d := by ring
      _ ≤ (4 * (8 * n - 1) ^ d) * (n * b) ^ d := Nat.mul_le_mul_right _ h
      _ = 4 * ((8 * n - 1) ^ d * (n * b) ^ d) := by ring
  -- combine with `hmono`
  have hmpos : 0 < m ^ d := by positivity
  have : 3 * Nat.choose (m + d) d * m ^ d ≤ 4 * Nat.choose (x + d) d * m ^ d := by
    calc 3 * Nat.choose (m + d) d * m ^ d = Nat.choose (m + d) d * (3 * m ^ d) := by ring
      _ ≤ Nat.choose (m + d) d * (4 * x ^ d) := Nat.mul_le_mul_left _ hpow
      _ = 4 * (Nat.choose (m + d) d * x ^ d) := by ring
      _ ≤ 4 * (Nat.choose (x + d) d * m ^ d) := Nat.mul_le_mul_left _ hmono
      _ = 4 * Nat.choose (x + d) d * m ^ d := by ring
  exact Nat.le_of_mul_le_mul_right this hmpos

/-- `C(m + a, a) m^{d − a} ≤ d! C(m + d, d)` for `a ≤ d`. -/
lemma choose_ratio_upper (m a d : ℕ) (had : a ≤ d) :
    Nat.choose (m + a) a * m ^ (d - a) ≤ d.factorial * Nat.choose (m + d) d := by
  have e1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left a m)
  have e2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d m)
  simp only [Nat.add_sub_cancel] at e1 e2
  -- `(m+a)! (m+a+1)^{d−a} ≤ (m+d)!`
  have hf := @Nat.factorial_mul_pow_le_factorial (m + a) (d - a)
  rw [show m + a + (d - a) = m + d by omega] at hf
  have hp : m ^ (d - a) ≤ (m + a + 1) ^ (d - a) := Nat.pow_le_pow_left (by omega) _
  have hfa : a.factorial ≤ d.factorial := Nat.factorial_le had
  have hmf : 0 < m.factorial := Nat.factorial_pos m
  have : Nat.choose (m + a) a * m ^ (d - a) * (a.factorial * m.factorial)
      ≤ d.factorial * Nat.choose (m + d) d * (a.factorial * m.factorial) := by
    calc Nat.choose (m + a) a * m ^ (d - a) * (a.factorial * m.factorial)
        = (m + a).factorial * m ^ (d - a) := by rw [← e1]; ring
      _ ≤ (m + a).factorial * (m + a + 1) ^ (d - a) := Nat.mul_le_mul_left _ hp
      _ ≤ (m + d).factorial := hf
      _ = Nat.choose (m + d) d * d.factorial * m.factorial := e2.symm
      _ ≤ d.factorial * Nat.choose (m + d) d * (a.factorial * m.factorial) := by
          have : 1 ≤ a.factorial := Nat.factorial_pos a
          nlinarith [Nat.zero_le (Nat.choose (m + d) d * d.factorial * m.factorial)]
  exact Nat.le_of_mul_le_mul_right this (by positivity)

/-- **Lemma A.5, the case `d = n − r` is impossible** (mult.tex 378–383), modulo the Hilbert
inequalities `UnionComparison`. -/
theorem union_impossible (n d b degV degW : ℕ) (hn : 1 ≤ n) (hd : d ≤ n)
    (hV : 1 ≤ degV) (hW : 1 ≤ degW)
    (H : UnionComparison n d b (8 * n ^ 2 * b) degV degW) : False := by
  have h1 := H.chain
  have h2 := choose_ratio_lower n b d hn hd
  set A := Nat.choose (8 * n ^ 2 * b - n * b + d) d
  set Bc := Nat.choose (8 * n ^ 2 * b + d) d
  have hB : 0 < Bc := Nat.choose_pos (by omega)
  have hmin : 2 * min degV degW ≤ degV + degW := by omega
  have : 3 * (degV + degW) * Bc ≤ 2 * (degV + degW) * Bc := by
    calc 3 * (degV + degW) * Bc = (degV + degW) * (3 * Bc) := by ring
      _ ≤ (degV + degW) * (4 * A) := Nat.mul_le_mul_left _ h2
      _ = 4 * ((degV + degW) * A) := by ring
      _ ≤ 4 * (min degV degW * Bc) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 * min degV degW) * Bc := by ring
      _ ≤ 2 * (degV + degW) * Bc := by gcongr
  have : 3 * (degV + degW) ≤ 2 * (degV + degW) := Nat.le_of_mul_le_mul_right this hB
  omega

/-- **Lemma A.5, degree of the enlargement** (mult.tex 384–392), modulo `HilbertComparison`:
with `c = 8n²`, `m = c b`, `T ≤ m c^n` (the stable scale is one of `T/c^{n+1},…,T`),
`s < r ≤ n`: `deg E · T^{r−s} ≤ K* · deg V`. -/
theorem separation_degree (n r s b T degV degE : ℕ) (hn : 1 ≤ n) (hsr : s < r) (hr : r ≤ n)
    (hT : T ≤ cst n * b * cst n ^ n)
    (H : HilbertComparison n r s b (cst n * b) degV degE) :
    degE * T ^ (r - s) ≤ Kst n * degV := by
  set m := cst n * b with hm
  set d := n - s
  set a := n - r
  have had : a ≤ d := by omega
  have hdn : d ≤ n := by omega
  have hda : d - a = r - s := by omega
  have h1 := H.chain
  have h2 := choose_ratio_lower n b d hn hdn
  have h3 := choose_ratio_upper m a d had
  have hm' : m = 8 * n ^ 2 * b := by simp [hm, cst]
  rw [hm'] at h1 h3
  have hB : 0 < Nat.choose (8 * n ^ 2 * b + d) d := Nat.choose_pos (by omega)
  have hdf : d.factorial ≤ n.factorial := Nat.factorial_le hdn
  -- `3 deg E · m^{d−a} ≤ 4 n! deg V`
  have key : 3 * degE * (8 * n ^ 2 * b) ^ (d - a) * Nat.choose (8 * n ^ 2 * b + d) d
      ≤ 4 * n.factorial * degV * Nat.choose (8 * n ^ 2 * b + d) d := by
    calc 3 * degE * (8 * n ^ 2 * b) ^ (d - a) * Nat.choose (8 * n ^ 2 * b + d) d
        = degE * (3 * Nat.choose (8 * n ^ 2 * b + d) d) * (8 * n ^ 2 * b) ^ (d - a) := by ring
      _ ≤ degE * (4 * Nat.choose (8 * n ^ 2 * b - n * b + d) d) * (8 * n ^ 2 * b) ^ (d - a) := by
          gcongr
      _ = 4 * (degE * Nat.choose (8 * n ^ 2 * b - n * b + d) d) * (8 * n ^ 2 * b) ^ (d - a) := by
          ring
      _ ≤ 4 * (degV * Nat.choose (8 * n ^ 2 * b + a) a) * (8 * n ^ 2 * b) ^ (d - a) := by gcongr
      _ = 4 * degV * (Nat.choose (8 * n ^ 2 * b + a) a * (8 * n ^ 2 * b) ^ (d - a)) := by ring
      _ ≤ 4 * degV * (d.factorial * Nat.choose (8 * n ^ 2 * b + d) d) := by gcongr
      _ ≤ 4 * degV * (n.factorial * Nat.choose (8 * n ^ 2 * b + d) d) := by gcongr
      _ = 4 * n.factorial * degV * Nat.choose (8 * n ^ 2 * b + d) d := by ring
  have key2 : 3 * degE * m ^ (r - s) ≤ 4 * n.factorial * degV := by
    rw [hm', ← hda]; exact Nat.le_of_mul_le_mul_right key hB
  have key3 : degE * m ^ (r - s) ≤ 2 * n.factorial * degV := by
    have h0 : 0 ≤ n.factorial * degV := Nat.zero_le _
    nlinarith [key2]
  -- `T^{r−s} ≤ m^{r−s} c^{n(n+1)}`
  have hc1 : 1 ≤ cst n := by unfold cst; nlinarith
  have hTpow : T ^ (r - s) ≤ m ^ (r - s) * cst n ^ (n * (n + 1)) := by
    calc T ^ (r - s) ≤ (m * cst n ^ n) ^ (r - s) := Nat.pow_le_pow_left hT _
      _ = m ^ (r - s) * cst n ^ (n * (r - s)) := by rw [mul_pow, ← pow_mul]
      _ ≤ m ^ (r - s) * cst n ^ (n * (n + 1)) := by
          gcongr <;> first | exact hc1 | omega | nlinarith
  calc degE * T ^ (r - s) ≤ degE * (m ^ (r - s) * cst n ^ (n * (n + 1))) :=
        Nat.mul_le_mul_left _ hTpow
    _ = degE * m ^ (r - s) * cst n ^ (n * (n + 1)) := by ring
    _ ≤ 2 * n.factorial * degV * cst n ^ (n * (n + 1)) := by gcongr
    _ = Kst n * degV := by unfold Kst; ring

end MahlerII.Mult
