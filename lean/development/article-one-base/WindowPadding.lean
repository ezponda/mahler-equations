import WindowDeficiency

/-! Rounding the manuscript's logarithmic padding on the actual primes. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

noncomputable def windowPadding (S : Alphabet) (L δ : ℝ) (p : S) : ℕ :=
  ⌈δ*Real.log L/Real.log p.val⌉₊

/-- Rounding permits the divisibility cover with a strict margin at
every prime and with a common upper bound on the added exponents. -/
theorem windowPadding_spec (S : Alphabet) (hs : PrimeSet S) (L δ σ : ℝ)
    (large : 1 < L) (δp : 0 < δ) (σp : 0 ≤ σ) (cap : δ ≤ σ*Real.log 2) :
    ∀ p : S, 0 < windowPadding S L δ p ∧
      (windowPadding S L δ p : ℝ) ≤ σ*Real.log L+1 ∧
      L^δ < (p.val : ℝ)^(windowPadding S L δ p+1) := by
  intro p
  let T := Real.log L
  let w := Real.log p.val
  let x := δ*T/w
  let n := windowPadding S L δ p
  have lp : 0 < L := zero_lt_one.trans large
  have tp : 0 < T := Real.log_pos large
  have wp : 0 < w := Real.log_pos (by exact_mod_cast (hs p p.property).one_lt)
  have w2 : Real.log 2 ≤ w :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (hs p p.property).two_le)
  have xp : 0 < x := div_pos (mul_pos δp tp) wp
  have exactCeil : 0 < n := by
    have := Nat.le_ceil x
    change x ≤ (n:ℝ) at this
    exact Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.cast_zero] at this; linarith)
  have xb : x ≤ σ*T := by
    apply (div_le_iff₀ wp).mpr
    have h := cap.trans (mul_le_mul_of_nonneg_left w2 σp)
    simpa [mul_assoc,mul_comm w T] using mul_le_mul_of_nonneg_right h tp.le
  refine ⟨exactCeil,(Nat.ceil_lt_add_one xp.le).le.trans (add_le_add_left xb _),?_⟩
  have ht := Nat.le_ceil x
  change x ≤ (n:ℝ) at ht
  have below := (div_le_iff₀ wp).mp ht
  have qpos : 0 < (p.val:ℝ) := by exact_mod_cast (hs p p.property).pos
  change L^δ < (p.val : ℝ)^(n+1)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos lp,Real.rpow_def_of_pos qpos,Real.exp_lt_exp]
  push_cast
  change T*δ < w*((n:ℝ)+1)
  nlinarith

end ArticleI.Manuscript
