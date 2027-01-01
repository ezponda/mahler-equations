import Core.Clearing208
import Mathlib.RingTheory.Derivation.Basic

/-!
# Heights under affine transport, with derivatives (Article II, Lemma 4.3, `core:height`, last sentence)

Printed statement: suppose that at step `h` an affine substitution uses `O((h+1)^b)` arguments `α^i`, `1 ≤ i = O(L^h)`,
its entries being sums of polynomially many evaluations of fixed rational functions at these arguments. Then after `k`
substitutions the polynomial can be cleared to integral coefficients with log house
`O(1 + u Σ_{h<k} (h+1)^b L^h)`. The bound also applies to fixed orders of derivatives with fixed chain rule factors per
step.

`height_of_jets` is the last sentence. The entries of the substitutions are sums of terms `w(α^i) · r^{(s)}(α^i)`, where
`r` runs through the fixed rational functions, `s ≤ S` is an order of derivation and `w` runs through a fixed finite set
`Γ` of polynomials, the chain rule factors: for a substitution `z ↦ z^q` they are products of the `q^i` and of powers of
`z`. The derivatives are those of the quotient rule; `jet_eq_iterate` proves that they are the iterated derivatives.

Difference: none in this clause. The counts are those of `II208.lemma43`: `Y k` bounds the number of the arguments, in
the print `Y k = (k+1)^b`, and the number `B k` of the terms and the dimensions may grow exponentially.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open Finset Real II105 II109 II208
open scoped NumberField Classical

variable {K : Type} [Field K]

/-- Numerator and denominator of the derivative of order `s` of a quotient of polynomials, by the quotient rule. -/
def jet : ℕ → Polynomial K × Polynomial K → Polynomial K × Polynomial K
  | 0, r => r
  | s + 1, r => ((jet s r).1.derivative * (jet s r).2 - (jet s r).1 * (jet s r).2.derivative, (jet s r).2 ^ 2)

theorem jet_denominator (s : ℕ) (r : Polynomial K × Polynomial K) : (jet s r).2 = r.2 ^ 2 ^ s := by
  induction s with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ s ih => rw [jet, ih, ← pow_mul, pow_succ]

/-- The pairs `jet s r` are the iterated derivatives of the rational function `r`, for every derivation `D` of a field
of functions that extends the derivative of polynomials. -/
theorem jet_eq_iterate {F : Type} [Field F] [Algebra K F] (D : Derivation K F F) (f : Polynomial K →ₐ[K] F)
    (inj : Function.Injective f) (hD : ∀ p, D (f p) = f p.derivative) (r : Polynomial K × Polynomial K)
    (hr : r.2 ≠ 0) (s : ℕ) : D^[s] (f r.1 / f r.2) = f (jet s r).1 / f (jet s r).2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h0 : f (jet s r).2 ≠ 0 := by
      rw [jet_denominator, map_pow]
      exact pow_ne_zero _ ((map_ne_zero_iff f inj).mpr hr)
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz_div, hD, hD, jet]
    simp only [map_sub, map_mul, map_pow, smul_eq_mul]
    field_simp

/-- `x` is a sum of at most `B` terms `w(α^i) r^{(s)}(α^i)` with `w ∈ Γ`, `r ∈ R` regular at `α^i`, `i ∈ N` and
`s ≤ S`. -/
def SumOfJets (α : K) (R : Finset (Polynomial K × Polynomial K)) (S : ℕ) (Γ : Finset (Polynomial K))
    (N : Finset ℕ) (B : ℝ) (x : K) : Prop :=
  ∃ (n : ℕ) (w : Fin n → Polynomial K) (s : Fin n → ℕ) (f : Fin n → Term K), (n : ℝ) ≤ B ∧
    (∀ i, w i ∈ Γ ∧ s i ≤ S ∧ f i ∈ legal α R N) ∧
    x = ∑ i, (w i).eval (α ^ (f i).2) *
      ((jet (s i) (f i).1).1.eval (α ^ (f i).2) / (jet (s i) (f i).1).2.eval (α ^ (f i).2))

/-- The rational functions `w r^{(s)}`. -/
def jetFunctions (R : Finset (Polynomial K × Polynomial K)) (S : ℕ) (Γ : Finset (Polynomial K)) :
    Finset (Polynomial K × Polynomial K) :=
  (Γ ×ˢ range (S + 1) ×ˢ R).image fun z => (z.1 * (jet z.2.1 z.2.2).1, (jet z.2.1 z.2.2).2)

theorem SumOfJets.sum {α : K} {R : Finset (Polynomial K × Polynomial K)} {S : ℕ} {Γ : Finset (Polynomial K)}
    {N : Finset ℕ} {B : ℝ} {x : K} (h : SumOfJets α R S Γ N B x) :
    SumOf α (legal α (jetFunctions R S Γ) N) B x := by
  obtain ⟨n, w, s, f, hn, ok, rfl⟩ := h
  refine ⟨n, fun i => ((w i * (jet (s i) (f i).1).1, (jet (s i) (f i).1).2), (f i).2), hn, fun i => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := ok i
    obtain ⟨h4, h5⟩ := mem_filter.mp h3
    obtain ⟨h6, h7⟩ := mem_product.mp h4
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨(w i, s i, (f i).1), ?_, rfl⟩, h7⟩, ?_⟩
    · exact mem_product.mpr ⟨h1, mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2), h6⟩⟩
    · change (jet (s i) (f i).1).2.eval (α ^ (f i).2) ≠ 0
      rw [jet_denominator, Polynomial.eval_pow]
      exact pow_ne_zero _ h5
  · refine sum_congr rfl fun i _ => ?_
    rw [II208.val, Polynomial.eval_mul, mul_div_assoc]

variable [CharZero K] [NumberField K]

/-- **Lemma 4.3, last sentence**: the bound for fixed orders of derivatives with fixed chain rule factors. The constant
`D` does not depend on the step `k`. -/
theorem height_of_jets (T : System K) (P : MvPolynomial (Fin (T.size 0)) K) (α : K)
    (R : Finset (Polynomial K × Polynomial K)) (S : ℕ) (Γ : Finset (Polynomial K))
    (L c : ℝ) (hl : 2 ≤ L) (hc : 1 ≤ c) (Y : ℕ → ℝ) (hy : ∀ k, 1 ≤ Y k) (N : ℕ → Finset ℕ) (B : ℕ → ℝ)
    (count : ∀ k, ((N k).card : ℝ) ≤ c * Y k) (args : ∀ k n, n ∈ N k → 1 ≤ n ∧ (n : ℝ) ≤ c * L ^ k)
    (size : ∀ k, 1 ≤ B k ∧ (1 + (T.size (k + 1) : ℝ)) * B k ≤ exp (c * Y k * L ^ k))
    (off : ∀ k i, SumOfJets α R S Γ (N k) (B k) (T.b k i))
    (mat : ∀ k i j, SumOfJets α R S Γ (N k) (B k) (T.M k i j)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k, ∃ z : K, z ≠ 0 ∧ ∀ m,
      Small (⊤ : IntermediateField ℚ K) (exp (D * (1 + P.totalDegree * ∑ h ∈ range k, Y h * L ^ h)))
        (z * (T.push P k).coeff m) :=
  II208.lemma43 T P α (jetFunctions R S Γ) L c hl hc Y hy N B count args size (fun k i => (off k i).sum)
    fun k i j => (mat k i j).sum

end CandidateII.Local
