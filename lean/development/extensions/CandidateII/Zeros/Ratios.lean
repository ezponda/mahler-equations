import CandidateII.Zeros.Setting

/-!
# The finite comparison of Section 6.1 (Article II)

For two points `y, y'` the article lists the reduced ratios `a/b` with `y = t^a`, `y' = t^b` for a common point `t`.
Taking absolute values, `a/b = log|y| / log|y'|`. So there is at most one such ratio for each pair, and finiteness of
the list needs no enumeration of algebraic integers.

* `ratioDen y y'`: the denominator of `log|y| / log|y'|` when this number is rational, and `1` otherwise.
* `ratio_unique`: the reduced ratio is determined by the pair.
* `ratioDen_eq`: if `y = t^a`, `y' = t^b` with `a, b` coprime, then `b = ratioDen y y'`.
* `exists_bound`: the hypothesis of Theorem 6.1 holds for some depth `H`.

Difference: the article enumerates the possible `t` in order to decide which ratios occur; here only finiteness is
proved, by a shorter argument. Deciding whether `log|y| / log|y'|` is rational is not treated.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II228 Finset
open scoped Classical

/-- `y = t^a`, `y' = t^b` give `a / b = log|y| / log|y'|`. -/
theorem ratio_eq {t : ℂ} (h0 : 0 < ‖t‖) (h1 : ‖t‖ < 1) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Real.log ‖t ^ a‖ / Real.log ‖t ^ b‖ = (a : ℝ) / b := by
  have hl : Real.log ‖t‖ ≠ 0 := (Real.log_neg h0 h1).ne
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [norm_pow, norm_pow, Real.log_pow, Real.log_pow]
  field_simp

/-- The denominator of `log|y| / log|y'|` if this number is rational, and `1` otherwise. -/
def ratioDen (y y' : ℂ) : ℕ :=
  if h : ∃ r : ℚ, (r : ℝ) = Real.log ‖y‖ / Real.log ‖y'‖ then h.choose.den else 1

theorem ratioDen_pos (y y' : ℂ) : 0 < ratioDen y y' := by
  rw [ratioDen]
  split
  · exact Rat.den_pos _
  · exact one_pos

/-- **The finite comparison.** For coprime `a, b > 0` and `y = t^a`, `y' = t^b`, `t` in the punctured disc, the number
`b` is determined by the pair `(y,y')`. -/
theorem ratioDen_eq {t : ℂ} (h0 : 0 < ‖t‖) (h1 : ‖t‖ < 1) {a b : ℕ} (hb : 0 < b) (cop : a.Coprime b) :
    ratioDen (t ^ a) (t ^ b) = b := by
  have hr : ∃ r : ℚ, (r : ℝ) = Real.log ‖t ^ a‖ / Real.log ‖t ^ b‖ :=
    ⟨(a : ℚ) / b, by rw [ratio_eq h0 h1 a hb]; push_cast; rfl⟩
  rw [ratioDen, dite_eq_left hr]
  have e : hr.choose = (((a : ℤ) : ℚ) / ((b : ℤ) : ℚ)) := by
    have h := hr.choose_spec.trans (ratio_eq h0 h1 a hb)
    apply Rat.cast_injective (α := ℝ)
    rw [h, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast, Int.cast_natCast]
  rw [e]
  exact_mod_cast Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hb)
    (by simpa using cop)

/-- The reduced ratio of a pair is unique. -/
theorem ratio_unique {t s : ℂ} (h0 : 0 < ‖t‖) (h1 : ‖t‖ < 1) (h2 : 0 < ‖s‖) (h3 : ‖s‖ < 1) {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (cop : a.Coprime b) (cop' : c.Coprime d) (e : t ^ a = s ^ c)
    (e' : t ^ b = s ^ d) : a = c ∧ b = d := by
  have hbd : b = d := by rw [← ratioDen_eq h0 h1 hb cop, e, e', ratioDen_eq h2 h3 hd cop']
  refine ⟨?_, hbd⟩
  have h := ratio_eq h0 h1 a hb
  rw [e, e', ratio_eq h2 h3 c hd, hbd] at h
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact_mod_cast ((div_left_inj' hd').mp h).symm

section Depth
variable {K : Type} [Field K] [Algebra K ℂ] {q m M : ℕ} (a : Alphabet K q m M)

theorem finite_zeros {d : ℕ} (hd : a.A d ≠ 0) : (zeros a d).Finite := by
  have ne : (a.A d).map (algebraMap K ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K ℂ).injective).mpr hd
  exact (Polynomial.finite_setOfPred_isRoot ne).subset (fun y hy => hy.2.2)

/-- A depth `H` as in Theorem 6.1 exists: `Bound a H` contains the explicit description of `H` in terms of the zero
sets, a prime `p ∣ q` and the exponents `s` and `k`. -/
theorem exists_bound (hq : 2 ≤ q) (lt : m < M) (lo : a.A m ≠ 0) (hi : a.A M ≠ 0) : ∃ H, Bound a H := by
  by_cases h1 : zeros a m = ∅
  · exact ⟨1, Or.inl h1⟩
  by_cases h2 : zeros a M = ∅
  · exact ⟨1, Or.inr (Or.inl h2)⟩
  have f1 := finite_zeros a lo
  have f2 := finite_zeros a hi
  obtain ⟨y1, hy1, min⟩ := Set.exists_min_image _ (fun y : ℂ => -Real.log ‖y‖) f1
    (Set.nonempty_iff_ne_empty.mpr h1)
  obtain ⟨y2, hy2, max⟩ := Set.exists_max_image _ (fun y : ℂ => -Real.log ‖y‖) f2
    (Set.nonempty_iff_ne_empty.mpr h2)
  have hL : 0 < -Real.log ‖y1‖ := neg_pos.mpr (Real.log_neg hy1.1 hy1.2.1)
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ q := Nat.minFac_dvd q
  have hv : 1 ≤ q.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp pd
  let T := f2.toFinset ×ˢ f2.toFinset
  let s := T.sup (fun w => (ratioDen w.1 w.2).factorization p)
  let C := -Real.log ‖y2‖ / -Real.log ‖y1‖
  have hr : (1 : ℝ) < (M : ℝ) / m := by
    rw [one_lt_div (Nat.cast_pos.mpr a.pm)]
    exact_mod_cast lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * ((q : ℝ) * m) ^ s) hr
  refine ⟨1 + s + k, Or.inr (Or.inr ⟨p, s, k, -Real.log ‖y1‖, -Real.log ‖y2‖, C, hp, pd, hL,
    (div_mul_cancel₀ _ hL.ne').ge, min, max, ?_, ?_, rfl⟩)⟩
  · intro t t0 t1 i j _ hj cop zi zj
    have h := ratioDen_eq t0 t1 hj cop
    have h3 : (ratioDen (t ^ i) (t ^ j)).factorization p ≤ s :=
      le_sup (f := fun w : ℂ × ℂ => (ratioDen w.1 w.2).factorization p) (b := (t ^ i, t ^ j))
        (mem_product.mpr ⟨f2.mem_toFinset.mpr zi, f2.mem_toFinset.mpr zj⟩)
    rw [h] at h3
    calc j.factorization p ≤ s := h3
      _ ≤ s * q.factorization p := Nat.le_mul_of_pos_right _ hv
      _ ≤ _ := Nat.le_add_left _ _
  · intro i hi'
    by_contra! hlt
    exact absurd (hi'.trans_lt hk) (not_lt.mpr (pow_le_pow_right₀ hr.le hlt.le))

end Depth

end CandidateII.Zeros
