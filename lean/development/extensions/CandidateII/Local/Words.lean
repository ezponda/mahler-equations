import Common

/-!
# Words in the substitutions and the face condition (Article II, Remark 5.7, `mixed:scope`)

Printed statement: fix a prime `p ∣ q` and let `L_max` be the largest substitution exponent. A word of length `k` in the
substitutions gives a dilation divisible by `p^k` and at most `L_max^k`. Even after multiplication by finitely many
initial labels, condition (ii) of the face theorem of the companion article therefore holds.

Condition (ii) there reads: there are fixed `c > 0` and `C ≥ 1` with `ν_p(s) log p ≥ c log s - C` for every supported
dilation `s`. It is written out in `words_face_condition`; nothing of the companion article is imported.

Difference: none for these two sentences. The next sentence of the remark (rank and ideal of the values) quotes the
companion article and is not stated here.

No external input.
-/

set_option autoImplicit false

namespace CandidateII.Local
open Real

/-- **Remark 5.7**, second paragraph. `S` is the finite set of initial labels; the letters `r` of a word are the
exponents of the substitutions, divisible by `q` and at most `L`. -/
theorem words_face_condition {q p L : ℕ} (prime : p.Prime) (hp : p ∣ q) (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ w : List ℕ, (∀ r ∈ w, q ∣ r ∧ 0 < r ∧ r ≤ L) →
      (p ^ w.length ∣ w.prod ∧ w.prod ≤ L ^ w.length) ∧
      ∀ a ∈ S, p ^ w.length ∣ a * w.prod ∧ a * w.prod ≤ S.sup id * L ^ w.length ∧
        c * log ((a * w.prod : ℕ) : ℝ) - C ≤ ((a * w.prod).factorization p : ℝ) * log p := by
  have P : 0 < log p := log_pos (by exact_mod_cast prime.one_lt)
  -- `L' = max(L, p)`, so that the logarithm is positive also when there is no letter
  set L' : ℕ := max L p with hL'
  have one : 1 < L' := prime.one_lt.trans_le (le_max_right _ _)
  have Q : 0 < log L' := log_pos (by exact_mod_cast one)
  set c := log p / log L' with hc
  have c0 : 0 < c := div_pos P Q
  refine ⟨c, max 1 (c * log (S.sup id : ℕ)), c0, le_max_left _ _, fun w hw => ?_⟩
  obtain ⟨d, h⟩ := Common.words (L := L) hp w fun r hr => ⟨(hw r hr).1, (hw r hr).2.2⟩
  refine ⟨⟨d, h⟩, fun a ha => ?_⟩
  have a0 := hS a ha
  have a1 : a ≤ S.sup id := Finset.le_sup (f := id) ha
  have w0 : 0 < w.prod := List.prod_pos fun r hr => (hw r hr).2.1
  have s0 : a * w.prod ≠ 0 := (Nat.mul_pos a0 w0).ne'
  have dvd : p ^ w.length ∣ a * w.prod := d.mul_left a
  refine ⟨dvd, Nat.mul_le_mul a1 h, ?_⟩
  have e : w.length ≤ (a * w.prod).factorization p := (prime.pow_dvd_iff_le_factorization s0).mp dvd
  have b : log ((a * w.prod : ℕ) : ℝ) ≤ log (S.sup id : ℕ) + w.length * log L' := by
    have m0 : (0 : ℝ) < (S.sup id : ℕ) := by exact_mod_cast a0.trans_le a1
    have l0 : (0 : ℝ) < (L' : ℝ) ^ w.length := pow_pos (by exact_mod_cast one.trans' one_pos) _
    rw [← log_pow, ← log_mul m0.ne' l0.ne']
    refine log_le_log (by exact_mod_cast Nat.mul_pos a0 w0) ?_
    exact_mod_cast (Nat.mul_le_mul a1 h).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left L p) _))
  have f : c * (w.length * log L') = w.length * log p := by
    rw [hc]
    field_simp
  have g : (w.length : ℝ) * log p ≤ ((a * w.prod).factorization p : ℝ) * log p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast e) P.le
  have k := mul_le_mul_of_nonneg_left b c0.le
  rw [mul_add, f] at k
  linarith [le_max_right (1 : ℝ) (c * log (S.sup id : ℕ))]

end CandidateII.Local
