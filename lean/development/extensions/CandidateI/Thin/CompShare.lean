import Exact.Rows
import Exact.Recurrence

/-!
# The share of `p` in a symbol whose denominator is `1` at `X_p = 0`

Article I, `papers/I/thin.tex`, paragraph "The share of `p` in `𝐲`": if a reduced denominator `D`
of an entry `U` of a symbol satisfies `X_x ∣ 1 − D`, then on the support of `U`
`log s(a) ≤ C₁ + a_x C₂`. Proof: `U = M + (1 − D) U`, and every monomial of `1 − D` raises the
exponent of `x` by at least `1`; induction on `a_x`. No geometric expansion is needed.

* `share_core`: `C₂` depends only on `D`; for every `M`, `U` with `D U = M` there is `C₁`.
* `share_of_section`: the form used by the consumer (`FinalShare`).
-/

set_option autoImplicit false
open ArticleI
open scoped Classical

namespace CandidateI.Thin.Comp
noncomputable section

theorem coe_sub_mv {T : Alphabet} (P Q : MvPolynomial T K) :
    ((P - Q : MvPolynomial T K) : RowRing T) = P - Q :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom P Q

/-- The monomials of a multiple of `X_x` have positive exponent at `x`. -/
theorem one_le_of_X_dvd {T : Alphabet} (x : T) {P : MvPolynomial T K}
    (h : MvPolynomial.X x ∣ P) : ∀ b ∈ P.support, 1 ≤ b x := by
  obtain ⟨q, rfl⟩ := h
  intro b hb
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul'] at hb
  split_ifs at hb with hx
  · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
  · exact absurd rfl hb

/-- **The share of `x` on the support of `U`, with `C₂` depending only on `D`.** -/
theorem share_core {T : Alphabet} (ht : PrimeSet T) (x : T) (D : MvPolynomial T K)
    (hQ : ∀ b ∈ (1 - D).support, 1 ≤ b x) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (M : MvPolynomial T K) (U : RowRing T), (D : RowRing T) * U = M →
      ∃ C₁ : ℝ, ∀ a : T →₀ ℕ, MvPowerSeries.coeff a U ≠ 0 →
        Real.log (index T a) ≤ C₁ + (a x : ℝ) * C₂ := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : MvPolynomial T K, Q = 1 - D := ⟨_, rfl⟩
  rw [← hQdef] at hQ
  have hC₂ : (0 : ℝ) < 1 + ∑ b ∈ Q.support, |Real.log (index T b)| :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨1 + ∑ b ∈ Q.support, |Real.log (index T b)|, hC₂, fun M U e => ?_⟩
  refine ⟨∑ a ∈ M.support, |Real.log (index T a)|, ?_⟩
  have hC₁ : (0 : ℝ) ≤ ∑ a ∈ M.support, |Real.log (index T a)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hU' : U = (M : RowRing T) + (Q : RowRing T) * U := by
    have hD : (D : RowRing T) = 1 - (Q : RowRing T) := by
      rw [hQdef, coe_sub_mv, MvPolynomial.coe_one]
      ring
    rw [hD, sub_mul, one_mul] at e
    linear_combination e
  have key : ∀ n : ℕ, ∀ a : T →₀ ℕ, a x = n → MvPowerSeries.coeff a U ≠ 0 →
      Real.log (index T a) ≤ ∑ a ∈ M.support, |Real.log (index T a)| +
        (n : ℝ) * (1 + ∑ b ∈ Q.support, |Real.log (index T b)|) := by
    intro n
    refine Nat.strong_induction_on (p := fun n => ∀ a : T →₀ ℕ, a x = n →
      MvPowerSeries.coeff a U ≠ 0 → Real.log (index T a) ≤ ∑ a ∈ M.support,
        |Real.log (index T a)| + (n : ℝ) * (1 + ∑ b ∈ Q.support, |Real.log (index T b)|))
      n (fun n ih => ?_)
    intro a ha hc
    rw [hU', map_add, MvPolynomial.coeff_coe] at hc
    by_cases hM : M.coeff a = 0
    · rw [hM, zero_add, MvPowerSeries.coeff_mul] at hc
      obtain ⟨⟨b, a'⟩, hba, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have hb : Q.coeff b ≠ 0 := by
        have h := left_ne_zero_of_mul hne
        rwa [MvPolynomial.coeff_coe] at h
      have ha' : MvPowerSeries.coeff a' U ≠ 0 := right_ne_zero_of_mul hne
      have hsum : b + a' = a := Finset.mem_antidiagonal.mp hba
      have hbx : 1 ≤ b x := hQ b (MvPolynomial.mem_support_iff.mpr hb)
      have hax : a' x < n := by
        have h := congrArg (fun c : T →₀ ℕ => c x) hsum
        simp only [Finsupp.add_apply] at h
        omega
      have ih' := ih (a' x) hax a' rfl ha'
      have hpb : (0 : ℝ) < index T b := by exact_mod_cast indexPos ht b
      have hpa : (0 : ℝ) < index T a' := by exact_mod_cast indexPos ht a'
      have hlog : Real.log (index T a) = Real.log (index T b) + Real.log (index T a') := by
        rw [← hsum, indexAdd, Nat.cast_mul, Real.log_mul hpb.ne' hpa.ne']
      have hlb : Real.log (index T b) ≤ 1 + ∑ b ∈ Q.support, |Real.log (index T b)| := by
        have h1 : Real.log (index T b) ≤ |Real.log (index T b)| := le_abs_self _
        have h2 : |Real.log (index T b)| ≤ ∑ b ∈ Q.support, |Real.log (index T b)| :=
          Finset.single_le_sum (f := fun b => |Real.log (index T b)|) (fun _ _ => abs_nonneg _)
            (MvPolynomial.mem_support_iff.mpr hb)
        linarith
      have hn : ((a' x : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hax
      have hm := mul_le_mul_of_nonneg_right hn hC₂.le
      rw [hlog]
      linarith
    · have h1 : Real.log (index T a) ≤ |Real.log (index T a)| := le_abs_self _
      have h2 : |Real.log (index T a)| ≤ ∑ a ∈ M.support, |Real.log (index T a)| :=
        Finset.single_le_sum (f := fun a => |Real.log (index T a)|) (fun _ _ => abs_nonneg _)
          (MvPolynomial.mem_support_iff.mpr hM)
      have h3 : (0 : ℝ) ≤ (n : ℝ) * (1 + ∑ b ∈ Q.support, |Real.log (index T b)|) :=
        mul_nonneg (Nat.cast_nonneg n) hC₂.le
      linarith
  exact fun a ha => key (a x) a rfl ha

/-- **The share of `x` on the support of an entry with denominator `D`, `X_x ∣ 1 − D`.** -/
theorem share_of_section {T : Alphabet} (ht : PrimeSet T) (x : T) {D M : MvPolynomial T K}
    (sec : MvPolynomial.X x ∣ 1 - D) {U : RowRing T} (e : (D : RowRing T) * U = M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ a, MvPowerSeries.coeff a U ≠ 0 →
      Real.log (index T a) ≤ C₁ + (a x : ℝ) * C₂ := by
  obtain ⟨C₂, hC₂, h⟩ := share_core ht x D (one_le_of_X_dvd x sec)
  obtain ⟨C₁, hC₁⟩ := h M U e
  exact ⟨C₁, C₂, hC₂.le, hC₁⟩

end
end CandidateI.Thin.Comp
