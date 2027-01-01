import trust.InputB

/-!
# Input (b) as printed is equivalent to `BakerInterface`

`CandidateTrust.PrintedInputB` is input (b) of Article I exactly as printed: for distinct primes
`p_1, …, p_k` there is `C` with `|Σ b_i log p_i| ≥ B^{-C}` whenever `B ≥ 2`, `|b_i| ≤ B` and the
form is nonzero. It is the statement of the stable `InputB104.inputB` (checked by `rfl` in
`trust.PrintedBCheck`).

`baker_of_printedInputB` proves `BakerInterface` (all finite sets of integers `≥ 2`) from it: every
`i ∈ S` is factored over the primes `P` dividing some element of `S`, so
`Σ_i u_i log i = Σ_{q ∈ P} u'_q log q` with `u'_q = Σ_i u_i v_q(i)` and `|u'_q| ≤ K T / log 2`,
`K = Σ_{i ∈ S} i`; the printed input at `B = max(2, K T / log 2)` gives the bound with
`A = max(C,0)(1 + log max(2, K / log 2))`, `X = 1`. With `CandidateTrust.InputB.inputB_of_baker`
this gives `baker_iff_printedInputB`.

`PrintedInputB` is a CONDITIONAL interface (not proved here); this module imports neither the
subspace provider nor the Matveev library.
-/

namespace CandidateTrust

open Real Finset

/-- CONDITIONAL interface: input (b) of Article I as printed (distinct primes; the statement of
`InputB104.inputB`). Not proved here. -/
def PrintedInputB : Prop :=
  ∀ {k : ℕ} (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∃ C : ℝ, ∀ (b : Fin k → ℤ) (B : ℝ), 2 ≤ B → (∀ i, |(b i : ℝ)| ≤ B) →
      (∑ i, (b i : ℝ) * log (p i)) ≠ 0 →
      B ^ (-C) ≤ |∑ i, (b i : ℝ) * log (p i)|

namespace PrintedB

/-- `log i = Σ_{q ∈ P} v_q(i) log q` for `i ≠ 0` and `P` containing the prime factors of `i`. -/
theorem log_eq_sum {i : ℕ} {P : Finset ℕ} (hP : i.primeFactors ⊆ P) :
    log (i : ℝ) = ∑ q ∈ P, (i.factorization q : ℝ) * log q := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ (by simpa using hP) _ (fun q _ => by simp)

/-- Input (b) as printed gives `BakerInterface`. -/
theorem baker_of_printedInputB (h : PrintedInputB) : BakerInterface := by
  intro S hS
  classical
  set P : Finset ℕ := S.biUnion Nat.primeFactors with hPdef
  have hsub : ∀ i ∈ S, i.primeFactors ⊆ P := fun i hi => Finset.subset_biUnion_of_mem _ hi
  set k := P.card
  let p : Fin k → ℕ := fun j => (P.equivFin.symm j : ℕ)
  have hp : ∀ j, (p j).Prime := by
    intro j
    have hm : p j ∈ P := (P.equivFin.symm j).2
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hm
    exact Nat.prime_of_mem_primeFactors hi
  have hd : Function.Injective p :=
    Subtype.val_injective.comp P.equivFin.symm.injective
  obtain ⟨C, hC⟩ := h p hp hd
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  set K : ℝ := ∑ i : S, ((i : ℕ) : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  set M : ℝ := max 2 (K / log 2)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hlogM : 0 ≤ log M := Real.log_nonneg (by linarith)
  refine ⟨C' * (1 + log M), 1, mul_nonneg hC' (by linarith), ?_⟩
  intro T hT u hu
  dsimp only
  intro hΛ
  -- the exponents over the primes of `P`
  let w : ℕ → ℤ := fun q => ∑ i : S, u i * ((i : ℕ).factorization q : ℤ)
  have hΛw : ∑ i : S, (u i : ℝ) * log ((i : ℕ) : ℝ) = ∑ q ∈ P, (w q : ℝ) * log q := by
    have e1 : ∀ i : S, (u i : ℝ) * log ((i : ℕ) : ℝ) =
        ∑ q ∈ P, (u i : ℝ) * ((i : ℕ).factorization q : ℝ) * log q := by
      intro i
      rw [log_eq_sum (hsub i i.2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [w, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  have hre : ∑ j, (w (p j) : ℝ) * log (p j) = ∑ q ∈ P, (w q : ℝ) * log q := by
    rw [← Finset.sum_coe_sort P (fun q => (w q : ℝ) * log q)]
    exact P.equivFin.symm.sum_comp (fun x : P => (w x : ℝ) * log (x : ℕ))
  set Λ := ∑ i : S, (u i : ℝ) * log ((i : ℕ) : ℝ)
  have hT1 : (1 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T / log 2 := div_nonneg (by linarith) l2.le
  -- the exponents are bounded by `K T / log 2`
  have hw : ∀ q, |(w q : ℝ)| ≤ T / log 2 * K := by
    intro q
    simp only [w, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 : (i : ℕ) ≠ 0 := by have := hS i i.2; omega
    have hf : ((i : ℕ).factorization q : ℝ) ≤ ((i : ℕ) : ℝ) := by
      exact_mod_cast (Nat.factorization_lt q hi0).le
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((i : ℕ).factorization q : ℝ) from Nat.cast_nonneg _)]
    exact mul_le_mul (hu i) hf (Nat.cast_nonneg _) hT0
  set B : ℝ := max 2 (T / log 2 * K)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBb : ∀ j, |(w (p j) : ℝ)| ≤ B := fun j => (hw _).trans (le_max_right _ _)
  have hne : (∑ j, (w (p j) : ℝ) * log (p j)) ≠ 0 := by rw [hre, ← hΛw]; exact hΛ
  have key := hC (fun j => w (p j)) B hB2 hBb hne
  rw [hre, ← hΛw] at key
  -- `B ≤ M T`
  have hBMT : B ≤ M * T := by
    refine max_le ?_ ?_
    · nlinarith
    · have : T / log 2 * K = K / log 2 * T := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hB0 : 0 < B := by linarith
  have hlogB : log B ≤ log M + log T := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log hB0 hBMT
  have hlogT : 0 ≤ log T := Real.log_nonneg hT1
  have step : B ^ (-C') ≤ B ^ (-C) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp [C', neg_le_neg_iff])
  rw [Real.rpow_def_of_pos hB0] at step
  refine le_trans ?_ (step.trans key)
  apply Real.exp_le_exp.2
  have h1 : C' * log B ≤ C' * (log M + log T) := mul_le_mul_of_nonneg_left hlogB hC'
  nlinarith [mul_nonneg hC' (mul_nonneg hlogM hlogT)]

/-- `BakerInterface` and input (b) as printed are equivalent. -/
theorem baker_iff_printedInputB : BakerInterface ↔ PrintedInputB :=
  ⟨fun baker _ p hp hd => CandidateTrust.InputB.inputB_of_baker baker p hp hd,
    baker_of_printedInputB⟩

end PrintedB

end CandidateTrust
