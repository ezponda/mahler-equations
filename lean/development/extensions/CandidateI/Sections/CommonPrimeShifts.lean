import CandidateI.ShiftsPrinted
import CandidateI.CommonPrime

/-!
# Article I, Section 8, "One common prime": the printed construction of the shifts

`CandidateI.CommonPrime` proves the conclusions of the paragraph with the scale `⌈exp M⌉`. Here is the construction as printed, at
`H = 2^M`, `G = M²`: `P_M` is the least power of `p` larger than `G`; it divides every member of `𝒩` and every sum in `𝒯_d`; and
`ℰ = P_M ℤ ∩ [0, H]` gives (shifts) with `c₀ = 1/p`, for all `d`, `J` at once.
-/

set_option autoImplicit false
open ArticleI I4Contacto I4Contacto.Effective Real Filter CandidateI.ShiftsPrinted

namespace CandidateI.Sections

/-- `P_M`, the least power of `p` strictly larger than `M²`. -/
def leastPower (p M : ℕ) : ℕ := p ^ (Nat.log p (M ^ 2) + 1)

theorem leastPower_spec {p : ℕ} (hp : p.Prime) {M : ℕ} (hM : 0 < M) :
    M ^ 2 < leastPower p M ∧ leastPower p M ≤ p * M ^ 2 ∧ ∀ k, M ^ 2 < p ^ k → leastPower p M ≤ p ^ k := by
  refine ⟨Nat.lt_pow_succ_log_self hp.one_lt _, ?_, fun k hk => ?_⟩
  · unfold leastPower
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p (pow_pos hM 2).ne')
  · exact Nat.pow_le_pow_right hp.pos (Nat.log_lt_of_lt_pow (pow_pos hM 2).ne' hk)

/-- **Section 8, one common prime**, the construction: if every allowed dilation `s` satisfies `ν_p(s) log p ≥ c log s - C` with `c > 0`, then for
all large integers `M` and all `d`, `J`, at the scale `H = 2^M` with `G = M²`, the number `P_M` divides every member of `𝒩` and every sum in
`𝒯_d`, and (shifts) holds with `c₀ = 1/p`. -/
theorem common_prime_shifts (S : Alphabet) {allow : ℕ → Prop} {p : ℕ} (hp : p.Prime) {c C : ℝ} (pc : 0 < c)
    (cond : ∀ s, allow s → c * log s - C ≤ (s.factorization p : ℝ) * log p) :
    ∀ᶠ M : ℕ in atTop, ∀ d J : ℕ,
      (∀ n ∈ printedN S allow (2 ^ M) M J, leastPower p M ∣ n) ∧
      (∀ t ∈ sumsAtMost (printedN S allow (2 ^ M) M J) d, leastPower p M ∣ t) ∧
      PrintedShifts S allow d J (1 / p) (2 ^ M) M (M ^ 2) := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have l2' : 1 ≤ 2 * log 2 := by have := log_two_gt_d9; linarith
  filter_upwards [CommonPrime.eventually_window (mul_pos pc l2) C (2 * (Fintype.card S + 2)), eventually_gt_atTop 1] with M hM hM1 d J
  set n₀ : ℕ := Fintype.card S + 2 with hn₀
  have M0 : 0 < M := by omega
  have Mr : (0 : ℝ) < M := by exact_mod_cast M0
  have lM : 0 ≤ log M := log_nonneg (by exact_mod_cast hM1.le)
  obtain ⟨Plow, Pup, -⟩ := leastPower_spec hp M0
  set P := leastPower p M with hP
  have Ppos : 0 < P := lt_of_le_of_lt (Nat.zero_le _) Plow
  have divN : ∀ n ∈ printedN S allow (2 ^ M) M J, P ∣ n := by
    rintro n ⟨-, -, s, hs, lo, hsn⟩
    refine dvd_trans ?_ hsn
    have powpos : (0 : ℝ) < (M : ℝ) ^ n₀ := pow_pos Mr _
    have spos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) lo
    have sl : (M : ℝ) * log 2 - n₀ * log M ≤ log s := by
      have h := log_le_log (by positivity) lo
      rwa [log_div (by positivity) powpos.ne', log_pow, log_pow] at h
    have h1 := cond s hs
    have h2 := mul_le_mul_of_nonneg_left sl pc.le
    have h3 : c * log 2 * ((M : ℝ) - (2 * n₀ : ℕ) * log M) ≤ c * ((M : ℝ) * log 2 - n₀ * log M) := by
      push_cast
      have h4 : 0 ≤ c * (n₀ : ℝ) * log M * (2 * log 2 - 1) := by
        have : 0 ≤ 2 * log 2 - 1 := by linarith
        positivity
      nlinarith
    have h5 : 2 * log M < (s.factorization p : ℝ) * log p := by linarith
    have h6 : M ^ 2 < p ^ s.factorization p := by
      have pr : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have : log ((M : ℝ) ^ 2) < log ((p : ℝ) ^ s.factorization p) := by
        rw [log_pow, log_pow]; exact_mod_cast h5
      have := (log_lt_log_iff (by positivity) (by positivity)).mp this
      exact_mod_cast this
    have h7 : Nat.log p (M ^ 2) + 1 ≤ s.factorization p := Nat.log_lt_of_lt_pow (pow_pos M0 2).ne' h6
    exact (pow_dvd_pow p h7).trans (Nat.ordProj_dvd s p)
  have divT : ∀ e, ∀ t ∈ sumsAtMost (printedN S allow (2 ^ M) M J) e, P ∣ t := by
    intro e
    induction e with
    | zero =>
      intro t ht
      have : t = 0 := by simpa [sumsAtMost] using ht
      rw [this]; exact dvd_zero _
    | succ e ih =>
      rintro t (ht | ⟨x, hx, y, hy, rfl⟩)
      · exact ih t ht
      · exact dvd_add (ih x hx) (divN y hy)
  refine ⟨divN, divT d, ?_⟩
  refine ⟨(Finset.range (2 ^ M / P + 1)).image fun i : ℕ => ((P * i : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    refine ⟨by positivity, ?_⟩
    have h : P * i ≤ 2 ^ M :=
      (Nat.mul_le_mul_left P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans (Nat.mul_div_le _ _)
    exact_mod_cast h
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · have pr : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have Pr : (0 : ℝ) < P := by exact_mod_cast Ppos
      have h1 : (2 : ℝ) ^ M ≤ P * ((2 ^ M / P + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_mul_div_succ (2 ^ M) Ppos).le
      have h2 : (P : ℝ) ≤ p * (M : ℝ) ^ 2 := by exact_mod_cast Pup
      have h3 : (0 : ℝ) ≤ ((2 ^ M / P + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (2 : ℝ) ^ M ≤ p * (M : ℝ) ^ 2 * ((2 ^ M / P + 1 : ℕ) : ℝ) := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
      rw [Nat.cast_pow, div_le_iff₀ (by positivity), one_div, inv_mul_le_iff₀ pr]
      calc (2 : ℝ) ^ M ≤ p * (M : ℝ) ^ 2 * ((2 ^ M / P + 1 : ℕ) : ℝ) := h4
        _ = p * (((2 ^ M / P + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2) := by ring
    · intro i k h
      have h' : P * i = P * k := by
        have h0 : ((P * i : ℕ) : ℤ) = ((P * k : ℕ) : ℤ) := h
        exact_mod_cast h0
      exact Nat.eq_of_mul_eq_mul_left Ppos h'
  · rintro x y ⟨j, hj, t, ht, rfl⟩ ⟨k, hk, u, hu, rfl⟩ lt
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t', rfl⟩ := divT d t ht
    obtain ⟨u', rfl⟩ := divT d u hu
    have P0 : (0 : ℤ) < P := by exact_mod_cast Ppos
    have hlt : ((M ^ 2 : ℕ) : ℤ) < P := by exact_mod_cast Plow
    have e1 : (((P * i : ℕ) : ℤ) + ((P * t' : ℕ) : ℤ)) = P * ((i : ℤ) + t') := by push_cast; ring
    have e2 : (((P * l : ℕ) : ℤ) + ((P * u' : ℕ) : ℤ)) = P * ((l : ℤ) + u') := by push_cast; ring
    rw [e1, e2] at lt ⊢
    have h1 : (i : ℤ) + t' + 1 ≤ (l : ℤ) + u' := Int.add_one_le_iff.mpr (lt_of_mul_lt_mul_left lt P0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 P0.le
    linarith [mul_add (P : ℤ) ((i : ℤ) + t') 1, mul_one (P : ℤ)]

end CandidateI.Sections
