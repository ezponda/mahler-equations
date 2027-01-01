import CandidateI.Printed.Dominance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 7.4 (`rayminors`): minors for the additional rays

Article I, Section 7.4 (`phases.tex`, lines 512 to 602). The bases are integers `b_1, …, b_f > 1`, no
two of them with a common power (the printed reduction to one primitive base for each direction). The
weights are `w_{iℓ} = ν_ℓ(b_i) log ℓ / log b_i`, `w_{0ℓ} = 0`, and `ω` is a positive lower bound for
the nonzero differences within a coordinate. The scales are
`H_j = H_0 M^{F_{n_*} - F_j}`, `n_* = f + 1`, and `R_{ij} = b_i^{⌊log_{b_i}(H_j / M^{s_0 + 1})⌋}`,
`R_{0j} = 1`. Rows are indexed by `Fin (f + 1)`, the row `j` of the paper being `j + 1` here; columns
by `Option (Fin f)`, with `none` for the column zero.
-/

set_option autoImplicit false

open Real Finset Filter

noncomputable section
namespace CandidateI.Printed

variable {f : ℕ}

/-- The base of a column, `1` for the column zero. -/
def rayBase (b : Fin f → ℕ) (i : Option (Fin f)) : ℕ := i.elim 1 b

/-- `w_{iℓ} = ν_ℓ(b_i) log ℓ / log b_i` and `w_{0ℓ} = 0`. -/
def rayWeight (b : Fin f → ℕ) (i : Option (Fin f)) (ℓ : ℕ) : ℝ :=
  i.elim 0 fun i => ((b i).factorization ℓ : ℝ) * log ℓ / log (b i)

/-- `H_j = H_0 M^{F_{n_*} - F_j}`, `n_* = f + 1`. -/
def rayScale (f : ℕ) (F : ℕ → ℕ) (H₀ M : ℝ) (j : ℕ) : ℝ := H₀ * M ^ (F (f + 1) - F j)

/-- `R_{ij} = b_i^{⌊log_{b_i}(H_j / M^{s_0 + 1})⌋}`, and `R_{0j} = 1`. -/
def rayFactor (b : Fin f → ℕ) (F : ℕ → ℕ) (s₀ : ℕ) (H₀ M : ℝ) (i : Option (Fin f)) (j : ℕ) : ℕ :=
  i.elim 1 fun i => b i ^ ⌊log (rayScale f F H₀ M j / M ^ (s₀ + 1)) / log (b i)⌋₊

/-- The matrix `C_{ji} = c_{ji} R_{ij} / R_{i n_*}`. -/
def rayMatrix (b : Fin f → ℕ) (F : ℕ → ℕ) (s₀ : ℕ) (H₀ M : ℝ)
    (c : Fin (f + 1) → Option (Fin f) → ℤ) : Matrix (Fin (f + 1)) (Option (Fin f)) ℤ :=
  fun j i => c j i * ((rayFactor b F s₀ H₀ M i (j + 1) / rayFactor b F s₀ H₀ M i (f + 1) : ℕ) : ℤ)

/-- Weights lie in `[0, 1]`. -/
theorem rayWeight_mem (b : Fin f → ℕ) (hb : ∀ i, 1 < b i) (i : Option (Fin f)) {ℓ : ℕ}
    (hℓ : 1 < ℓ) : 0 ≤ rayWeight b i ℓ ∧ rayWeight b i ℓ ≤ 1 := by
  cases i with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some i =>
    have lb : 0 < log (b i : ℝ) := log_pos (by exact_mod_cast hb i)
    have ll : 0 < log (ℓ : ℝ) := log_pos (by exact_mod_cast hℓ)
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ll.le) lb.le, (div_le_one lb).mpr ?_⟩
    have h := StableI.Face.factorization_mul_log_le (x := (b i : ℤ))
      (by exact_mod_cast (by have := hb i; omega : b i ≠ 0)) ℓ hℓ
    simpa using h

/-- At a fixed prime all positive entries are distinct, since equality would make two bases have a
common power. -/
theorem rayWeight_ne (b : Fin f → ℕ) (hb : ∀ i, 1 < b i)
    (indep : ∀ i i', i ≠ i' → ∀ m n : ℕ, 0 < m → b i ^ m ≠ b i' ^ n) {ℓ : ℕ} (hℓ : 1 < ℓ)
    {i i' : Option (Fin f)} (ne : i ≠ i') (pos : 0 < rayWeight b i ℓ) :
    rayWeight b i ℓ ≠ rayWeight b i' ℓ := by
  intro eq
  cases i with
  | none => exact lt_irrefl _ pos
  | some i =>
    cases i' with
    | none => rw [eq] at pos; exact lt_irrefl _ pos
    | some i' =>
      have lb (i) : 0 < log (b i : ℝ) := log_pos (by exact_mod_cast hb i)
      have ll : 0 < log (ℓ : ℝ) := log_pos (by exact_mod_cast hℓ)
      have pos' : 0 < rayWeight b (some i') ℓ := eq ▸ pos
      change 0 < ((b i').factorization ℓ : ℝ) * log ℓ / log (b i') at pos'
      have ν : 0 < (b i').factorization ℓ := by
        rcases Nat.eq_zero_or_pos ((b i').factorization ℓ) with z | z
        · rw [z, Nat.cast_zero, zero_mul, zero_div] at pos'
          exact absurd pos' (lt_irrefl _)
        · exact z
      change ((b i).factorization ℓ : ℝ) * log ℓ / log (b i) =
        ((b i').factorization ℓ : ℝ) * log ℓ / log (b i') at eq
      rw [div_eq_div_iff (lb i).ne' (lb i').ne'] at eq
      have cross : ((b i').factorization ℓ : ℝ) * log (b i) =
          ((b i).factorization ℓ : ℝ) * log (b i') := by
        apply mul_right_cancel₀ ll.ne'
        linear_combination -eq
      have pw : b i ^ (b i').factorization ℓ = b i' ^ (b i).factorization ℓ := by
        have p1 : (0 : ℝ) < (b i : ℝ) ^ (b i').factorization ℓ :=
          pow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hb i))) _
        have p2 : (0 : ℝ) < (b i' : ℝ) ^ (b i).factorization ℓ :=
          pow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hb i'))) _
        have := log_injOn_pos (Set.mem_Ioi.mpr p1) (Set.mem_Ioi.mpr p2)
          (by rw [log_pow, log_pow, cross])
        exact_mod_cast this
      exact indep i i' (fun h => ne (congrArg some h)) _ _ ν pw

/-- The rounded exponents: `⌊log_b (X M^e)⌋ - ⌊log_b X⌋` times `log b` is `e log M` up to `log b`. -/
theorem quotient_log {b : ℕ} (hb : 1 < b) {X M : ℝ} (pX : 1 ≤ X) (pM : 1 ≤ M) (e : ℕ) :
    ⌊log X / log b⌋₊ ≤ ⌊log (X * M ^ e) / log b⌋₊ ∧
      |((⌊log (X * M ^ e) / log b⌋₊ - ⌊log X / log b⌋₊ : ℕ) : ℝ) * log b - e * log M| ≤ log b := by
  set L := log (b : ℝ)
  have pl : 0 < L := log_pos (by exact_mod_cast hb)
  have pm : 0 < M := by linarith
  have px' : 0 < X := by linarith
  set u := log X / L
  set y := log (X * M ^ e) / L
  have pu : 0 ≤ u := div_nonneg (log_nonneg pX) pl.le
  have uy : u ≤ y := div_le_div_of_nonneg_right
    (log_le_log px' (le_mul_of_one_le_right px'.le (one_le_pow₀ pM))) pl.le
  have d : ⌊u⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono uy
  have gap : (y - u) * L = e * log M := by
    simp only [u, y]
    rw [log_mul px'.ne' (pow_ne_zero _ pm.ne'), log_pow]
    field_simp
    ring
  have le : |((⌊y⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) - (y - u)| ≤ 1 := by
    rw [Nat.cast_sub d, abs_le]
    constructor <;> linarith [Nat.floor_le pu, Nat.floor_le (pu.trans uy),
      Nat.lt_floor_add_one u, Nat.lt_floor_add_one y]
  refine ⟨d, ?_⟩
  rw [← gap, ← sub_mul, abs_mul, abs_of_pos pl]
  nlinarith

/-- **Lemma 7.4 (`rayminors`).** Let `F_1 = 0` and `ω F_j > 10 (f+2)³ (F_{j-1} + A + 2)` for
`2 ≤ j ≤ n_* = f + 1`, and let `U = (f+2)² (F_{n_*} + A + 5)`. For all sufficiently large `M`, for
every reference scale with `κ₁ M ≤ log H_0`, and uniformly in the integers `|c_{ji}| ≤ M^A`, every
minor of `C_{ji} = c_{ji} R_{ij} / R_{i n_*}` has absolute value at most `M^U`, and a minor is nonzero
whenever at least one product in its determinant expansion is nonzero.

Difference: the printed `log H_0 ≍ M` is used only through the lower bound. Uses: none. -/
theorem ray_minors {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : Fin f → ℕ) (hb : ∀ i, 1 < b i)
    (supp : ∀ i, (b i).primeFactors ⊆ S)
    (indep : ∀ i i', i ≠ i' → ∀ m n : ℕ, 0 < m → b i ^ m ≠ b i' ^ n)
    {ω : ℝ} (hω : 0 < ω)
    (sep : ∀ ℓ ∈ S, ∀ i i', rayWeight b i ℓ ≠ rayWeight b i' ℓ →
      ω ≤ |rayWeight b i ℓ - rayWeight b i' ℓ|)
    (A s₀ : ℕ) (F : ℕ → ℕ) (F1 : F 1 = 0)
    (sched : ∀ j, 2 ≤ j → j ≤ f + 1 → 10 * ((f : ℝ) + 2) ^ 3 * (F (j - 1) + A + 2) < ω * F j)
    {κ₁ : ℝ} (hκ : 0 < κ₁) :
    ∀ᶠ M : ℝ in atTop, ∀ H₀ : ℝ, 0 < H₀ → κ₁ * M ≤ log H₀ →
      ∀ c : Fin (f + 1) → Option (Fin f) → ℤ, (∀ j i, |(c j i : ℝ)| ≤ M ^ A) →
        ∀ (n : ℕ) (rows : Fin n → Fin (f + 1)) (cols : Fin n → Option (Fin f)),
          Function.Injective rows → Function.Injective cols →
          |((((rayMatrix b F s₀ H₀ M c).submatrix rows cols).det : ℤ) : ℝ)| ≤
              M ^ ((f + 2) ^ 2 * (F (f + 1) + A + 5)) ∧
            ((∃ σ : Equiv.Perm (Fin n), ∏ u, rayMatrix b F s₀ H₀ M c (rows u) (cols (σ u)) ≠ 0) →
              ((rayMatrix b F s₀ H₀ M c).submatrix rows cols).det ≠ 0) := by
  classical
  -- constants
  obtain ⟨L, pL, bL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, log (b i : ℝ) ≤ L :=
    ⟨∑ i, log (b i : ℝ), Finset.sum_nonneg fun _ _ => log_natCast_nonneg _,
      fun i => Finset.single_le_sum (f := fun i => log (b i : ℝ))
        (fun _ _ => log_natCast_nonneg _) (Finset.mem_univ i)⟩
  let K₀ := (4 + 2 * f) * L + log (f + 1).factorial + ∑ ℓ ∈ S, log (ℓ : ℝ) + (f + 1) * L
  have pK₀ : 0 ≤ K₀ := by
    have h1 : 0 ≤ log ((f + 1).factorial : ℝ) := log_natCast_nonneg _
    have h2 : 0 ≤ ∑ ℓ ∈ S, log (ℓ : ℝ) := Finset.sum_nonneg fun _ _ => log_natCast_nonneg _
    unfold K₀
    positivity
  have large : ∀ᶠ M : ℝ in atTop, (s₀ + 1 : ℝ) * log M ≤ κ₁ * M := by
    have h := isLittleO_log_id_atTop.def (show 0 < κ₁ / (s₀ + 1) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M hM h1
    rw [Real.norm_of_nonneg (log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hM
    have := mul_le_mul_of_nonneg_left hM (show (0 : ℝ) ≤ s₀ + 1 by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  filter_upwards [eventually_ge_atTop (exp K₀), large] with M hM big
  intro H₀ pH scale c hc n rows cols rowsInj colsInj
  have M1 : 1 ≤ M := (one_le_exp pK₀).trans hM
  have Mpos : 0 < M := by linarith
  have logM : K₀ ≤ log M := by
    have := log_le_log (exp_pos _) hM
    rwa [log_exp] at this
  have lM : 0 ≤ log M := log_nonneg M1
  -- the exponents of the scales
  have wle {ℓ : ℕ} (hℓ : ℓ ∈ S) (i) := rayWeight_mem b hb i (hS ℓ hℓ).one_lt
  have hasPrime (i : Fin f) : ∃ ℓ ∈ S, 0 < rayWeight b (some i) ℓ := by
    obtain ⟨ℓ, pℓ, dvd⟩ := Nat.exists_prime_and_dvd (hb i).ne'
    have b0 : b i ≠ 0 := by have := hb i; omega
    refine ⟨ℓ, supp i (Nat.mem_primeFactors.mpr ⟨pℓ, dvd, b0⟩), ?_⟩
    have ν : 0 < (b i).factorization ℓ := pℓ.factorization_pos_of_dvd b0 dvd
    have h1 : (0 : ℝ) < (b i).factorization ℓ := by exact_mod_cast ν
    have h2 : 0 < log (ℓ : ℝ) := log_pos (by exact_mod_cast pℓ.one_lt)
    have h3 : 0 < log (b i : ℝ) := log_pos (by exact_mod_cast hb i)
    change 0 < ((b i).factorization ℓ : ℝ) * log ℓ / log (b i)
    positivity
  have ω1 (h : 0 < f) : ω ≤ 1 := by
    obtain ⟨ℓ, hℓ, pos⟩ := hasPrime ⟨0, h⟩
    have := sep ℓ hℓ (some ⟨0, h⟩) none (by
      change rayWeight b (some ⟨0, h⟩) ℓ ≠ 0
      exact pos.ne')
    change ω ≤ |rayWeight b (some ⟨0, h⟩) ℓ - 0| at this
    rw [sub_zero, abs_of_pos pos] at this
    exact this.trans (wle hℓ _).2
  have step (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ f + 1) : F (j - 1) ≤ F j := by
    have h := sched j h2 hj
    have o := ω1 (by omega)
    have f1 : (1 : ℝ) ≤ 10 * ((f : ℝ) + 2) ^ 3 := by
      have : (1 : ℝ) ≤ ((f : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) f])
      linarith
    have a : (F (j - 1) : ℝ) ≤ F j := by
      have x0 : (0 : ℝ) ≤ F (j - 1) := Nat.cast_nonneg _
      have x1 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      have x2 : (0 : ℝ) ≤ F j := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast a
  have mono {j j' : ℕ} (h1 : 1 ≤ j) (hjj : j ≤ j') (hj : j' ≤ f + 1) : F j ≤ F j' := by
    induction j', hjj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (ih (by omega)).trans (step (i + 1) (by omega) hj)
  -- quotients of the ray factors
  let X := H₀ / M ^ (s₀ + 1)
  have pX : 1 ≤ X := by
    rw [one_le_div (by positivity), ← log_le_log_iff (by positivity) pH, log_pow]
    push_cast
    exact big.trans scale
  let E : ℕ → ℕ := fun j => F (f + 1) - F j
  have scaleEq (j : ℕ) : rayScale f F H₀ M j / M ^ (s₀ + 1) = X * M ^ E j := by
    unfold rayScale X E
    ring
  let k : Fin (f + 1) → Option (Fin f) → ℕ := fun j i => i.elim 0 fun i =>
    ⌊log (X * M ^ E (j + 1)) / log (b i)⌋₊ - ⌊log X / log (b i)⌋₊
  have entries (j : Fin (f + 1)) (i : Option (Fin f)) :
      rayMatrix b F s₀ H₀ M c j i = c j i * (rayBase b i : ℤ) ^ k j i := by
    unfold rayMatrix
    congr 1
    cases i with
    | none => simp [rayFactor, rayBase, k]
    | some i =>
      have q := (quotient_log (hb i) pX M1 (E (j + 1))).1
      change ((b i ^ ⌊log (rayScale f F H₀ M (j + 1) / M ^ (s₀ + 1)) / log (b i)⌋₊ /
        b i ^ ⌊log (rayScale f F H₀ M (f + 1) / M ^ (s₀ + 1)) / log (b i)⌋₊ : ℕ) : ℤ) = _
      rw [scaleEq, scaleEq, show E (f + 1) = 0 from Nat.sub_self _, pow_zero, mul_one,
        Nat.pow_div q (by have := hb i; omega)]
      push_cast
      rfl
  have kLog (j : Fin (f + 1)) (i : Fin f) :
      |(k j (some i) : ℝ) * log (b i) - E (j + 1) * log M| ≤ log (b i) :=
    (quotient_log (hb i) pX M1 (E (j + 1))).2
  have card : n ≤ f + 1 := by
    have := Fintype.card_le_of_injective rows rowsInj
    simpa using this
  constructor
  · -- the upper bound
    have Eup (j : ℕ) : (E j : ℝ) ≤ F (f + 1) := by exact_mod_cast Nat.sub_le _ _
    have entry (u v : Fin n) :
        |(((rayMatrix b F s₀ H₀ M c).submatrix rows cols u v : ℤ) : ℝ)| ≤
          M ^ A * (exp L * M ^ F (f + 1)) := by
      rw [Matrix.submatrix_apply, entries, Int.cast_mul, abs_mul]
      refine mul_le_mul (hc _ _) ?_ (abs_nonneg _) (by positivity)
      push_cast
      rw [abs_of_nonneg (by positivity)]
      cases cols v with
      | none =>
        have : (1 : ℝ) ≤ exp L * M ^ F (f + 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_exp pL) (one_le_pow₀ M1)
        simpa [rayBase, k] using this
      | some i =>
        have pb : (0 : ℝ) < b i := by exact_mod_cast (Nat.zero_lt_one.trans (hb i))
        have up := (abs_le.mp (kLog (rows u) i)).2
        change (b i : ℝ) ^ k (rows u) (some i) ≤ _
        rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
          log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow]
        have := mul_le_mul_of_nonneg_right (Eup (rows u + 1)) lM
        linarith [bL i]
    have bound := StableI.Face.abs_det_le ((rayMatrix b F s₀ H₀ M c).submatrix rows cols) entry
    refine bound.trans ?_
    have Y1 : (1 : ℝ) ≤ M ^ A * (exp L * M ^ F (f + 1)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ M1)
        (one_le_mul_of_one_le_of_one_le (one_le_exp pL) (one_le_pow₀ M1))
    have h1 : (n.factorial : ℝ) * (M ^ A * (exp L * M ^ F (f + 1))) ^ n ≤
        (f + 1).factorial * (M ^ A * (exp L * M ^ F (f + 1))) ^ (f + 1) :=
      mul_le_mul (by exact_mod_cast Nat.factorial_le card) (pow_le_pow_right₀ Y1 card)
        (by positivity) (by positivity)
    refine h1.trans ?_
    have h2 : ((f + 1).factorial : ℝ) * exp L ^ (f + 1) ≤ M := by
      rw [← log_le_log_iff (by positivity) Mpos, log_mul (by positivity) (by positivity), log_pow,
        log_exp]
      refine le_trans ?_ logM
      have h2 : 0 ≤ ∑ ℓ ∈ S, log (ℓ : ℝ) := Finset.sum_nonneg fun _ _ => log_natCast_nonneg _
      have h3 : 0 ≤ (4 + 2 * (f : ℝ)) * L := by positivity
      unfold K₀
      push_cast
      linarith
    calc ((f + 1).factorial : ℝ) * (M ^ A * (exp L * M ^ F (f + 1))) ^ (f + 1)
        = ((f + 1).factorial * exp L ^ (f + 1)) * M ^ ((A + F (f + 1)) * (f + 1)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, add_mul, pow_add]
          ring
      _ ≤ M * M ^ ((A + F (f + 1)) * (f + 1)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M ^ (1 + (A + F (f + 1)) * (f + 1)) := by rw [pow_add, pow_one]
      _ ≤ M ^ ((f + 2) ^ 2 * (F (f + 1) + A + 5)) := by
          refine pow_le_pow_right₀ M1 ?_
          nlinarith [Nat.zero_le (A + F (f + 1)), Nat.zero_le f,
            Nat.mul_le_mul_left (A + F (f + 1)) (show f + 1 ≤ (f + 2) ^ 2 by nlinarith)]
  · -- nonvanishing
    rintro ⟨σ, hσ⟩
    let G : ℕ → ℕ := fun r => F (max 1 (f + 1 - r))
    let T : ℕ → ℝ := fun r => ((F (f + 1) : ℝ) - G r) * log M
    have Gmono (r : ℕ) : G (r + 1) ≤ G r := mono (le_max_left _ _) (by omega) (by omega)
    have Tmono : Monotone T := monotone_nat_of_le_succ fun r => by
      have : (G (r + 1) : ℝ) ≤ G r := by exact_mod_cast Gmono r
      exact mul_le_mul_of_nonneg_right (by linarith) lM
    have GN : G f = 0 := by
      unfold G
      rw [show max 1 (f + 1 - f) = 1 by omega, F1]
    let K := (4 + 2 * (f : ℝ)) * L + (f + 1) * log (M ^ A) + log f.factorial + ∑ ℓ ∈ S, log (ℓ : ℝ)
    have hK (ℓ : ℕ) (hℓ : ℓ ∈ S) :
        (4 + 2 * (f : ℝ)) * L + (f + 1) * log (M ^ A) + log f.factorial + log ℓ ≤ K := by
      have := Finset.single_le_sum (f := fun ℓ : ℕ => log (ℓ : ℝ))
        (fun _ _ => log_natCast_nonneg _) hℓ
      unfold K
      linarith
    have hier (r : ℕ) (hr : r < f) :
        f * (T f - T (r + 1)) + K ≤ ω * (T (r + 1) - T r) := by
      have h := sched (f + 1 - r) (by omega) (by omega)
      have o := ω1 (by omega)
      have g1 : G (r + 1) = F (f + 1 - r - 1) := by
        unfold G
        congr 1
        omega
      have g0 : G r = F (f + 1 - r) := by
        unfold G
        congr 1
        omega
      rw [← g1, ← g0] at h
      have x0 : (0 : ℝ) ≤ G (r + 1) := Nat.cast_nonneg _
      have x1 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      have xf : (0 : ℝ) ≤ f := Nat.cast_nonneg _
      have main : (f : ℝ) * G (r + 1) + ((f + 1) * A + 1) ≤ ω * ((G r : ℝ) - G (r + 1)) := by
        have cube : (f : ℝ) + 2 ≤ 10 * ((f : ℝ) + 2) ^ 3 := by
          have : (1 : ℝ) ≤ ((f : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
          nlinarith
        have h1 : ((f : ℝ) + 2) * (G (r + 1) + A + 2) ≤
            10 * ((f : ℝ) + 2) ^ 3 * (G (r + 1) + A + 2) :=
          mul_le_mul_of_nonneg_right cube (by linarith)
        have h2 : ω * (G (r + 1) : ℝ) ≤ G (r + 1) := mul_le_of_le_one_left x0 o
        nlinarith [mul_nonneg xf x1, mul_nonneg xf x0]
      have h2 := mul_le_mul_of_nonneg_right main lM
      have fac : log (f.factorial : ℝ) ≤ log (f + 1).factorial :=
        log_le_log (by exact_mod_cast Nat.factorial_pos f)
          (by exact_mod_cast Nat.factorial_le (Nat.le_succ f))
      have fL : 0 ≤ ((f : ℝ) + 1) * L := by positivity
      have k0 : (4 + 2 * (f : ℝ)) * L + log f.factorial + ∑ ℓ ∈ S, log (ℓ : ℝ) ≤ log M := by
        unfold K₀ at logM
        linarith
      unfold T K
      rw [GN, log_pow, Nat.cast_zero]
      nlinarith only [h2, k0]
    have MA : (1 : ℝ) ≤ M ^ A := one_le_pow₀ M1
    have ne : ∀ u, ((rayMatrix b F s₀ H₀ M c).submatrix rows cols) u (σ u) ≠ 0 :=
      fun u => Finset.prod_ne_zero_iff.mp hσ u (Finset.mem_univ u)
    refine det_ne_zero_of_transversal S hS f f T Tmono hω.le pL MA hK hier n card _
      (fun i => rayBase b (cols i)) (fun i ℓ => if ℓ ∈ S then rayWeight b (cols i) ℓ else 0)
      (fun u => f - (rows u).val) (fun u i => k (rows u) (cols i)) (fun u i => c (rows u) (cols i))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun u i => entries _ _) ?_ ?_ ⟨σ, ne⟩
    · intro i
      cases cols i with
      | none => exact one_pos
      | some i => exact Nat.zero_lt_one.trans (hb i)
    · intro i ℓ
      split
      · next h => exact (wle h _).1
      · exact le_rfl
    · intro i j ij
      have ne' : cols i ≠ cols j := fun h => ij (colsInj h)
      change 1 < rayBase b (cols i) ∨ 1 < rayBase b (cols j)
      cases hi : cols i with
      | some i => exact Or.inl (hb i)
      | none =>
        cases hj : cols j with
        | some j => exact Or.inr (hb j)
        | none => exact absurd (hi.trans hj.symm) ne'
    · intro i h
      change 1 < rayBase b (cols i) at h
      cases hi : cols i with
      | none => rw [hi] at h; exact absurd h (lt_irrefl _)
      | some i =>
        obtain ⟨ℓ, hℓ, pos⟩ := hasPrime i
        exact ⟨ℓ, hℓ, by rw [ite_eq_left hℓ]; exact pos⟩
    · intro i j ij ℓ hℓ pos
      beta_reduce at pos ⊢
      rw [ite_eq_left hℓ] at pos ⊢
      rw [ite_eq_left hℓ]
      exact sep ℓ hℓ _ _ (rayWeight_ne b hb indep (hS ℓ hℓ).one_lt (fun h => ij (colsInj h)) pos)
    · intro u v h
      have h' : f - (rows u).val = f - (rows v).val := h
      apply rowsInj
      apply Fin.ext
      have := (rows u).isLt
      have := (rows v).isLt
      omega
    · exact fun u => Nat.sub_le _ _
    · intro u i
      have := hc (rows u) (cols i)
      rwa [← Int.cast_abs, ← Nat.cast_natAbs] at this
    · intro u i ℓ hℓ
      have lev : T (f - (rows u).val) = E (rows u + 1) * log M := by
        have hu := (rows u).isLt
        have g : G (f - (rows u).val) = F (rows u + 1) := by
          unfold G
          congr 1
          omega
        unfold T E
        rw [g, Nat.cast_sub (mono (by omega) (by omega) le_rfl)]
      rw [ite_eq_left hℓ, lev]
      cases hi : cols i with
      | none =>
        change |((0 : ℕ) : ℝ) * _ * _ - _ * 0| ≤ L
        simpa using pL
      | some i =>
        have lb : 0 < log (b i : ℝ) := log_pos (by exact_mod_cast hb i)
        have w := wle hℓ (some i)
        have e : (k (rows u) (some i) : ℝ) * ((b i).factorization ℓ : ℝ) * log ℓ -
            E (rows u + 1) * log M * rayWeight b (some i) ℓ =
            ((k (rows u) (some i) : ℝ) * log (b i) - E (rows u + 1) * log M) *
              rayWeight b (some i) ℓ := by
          change _ - _ * (((b i).factorization ℓ : ℝ) * log ℓ / log (b i)) =
            _ * (((b i).factorization ℓ : ℝ) * log ℓ / log (b i))
          field_simp
        change |(k (rows u) (some i) : ℝ) * ((b i).factorization ℓ : ℝ) * log ℓ - _| ≤ L
        rw [e, abs_mul, abs_of_nonneg w.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) w.2).trans ((kLog _ i).trans (bL i))
    · intro u i h
      have lev : T (f - (rows u).val) = E (rows u + 1) * log M := by
        have hu := (rows u).isLt
        have g : G (f - (rows u).val) = F (rows u + 1) := by
          unfold G
          congr 1
          omega
        unfold T E
        rw [g, Nat.cast_sub (mono (by omega) (by omega) le_rfl)]
      rw [lev]
      cases hi : cols i with
      | none => rw [hi] at h; exact absurd h (lt_irrefl _)
      | some i => exact (kLog _ i).trans (bL i)

end CandidateI.Printed
