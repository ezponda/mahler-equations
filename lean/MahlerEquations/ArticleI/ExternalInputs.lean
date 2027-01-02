import MinimalSumHeight
import Exact.Targets
import ArticleOne.I4DispersaExternal
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The two results that Article I takes from the literature

Section 3 of the article uses two published theorems. They are stated here as in the article, which says that `0 < ε < 1` suffices in the first:

* `EvertseCorollary`, input (a): J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984),
  Corollary 1, with `c = 1` and `d = 1 - ε`;
* `LogarithmBound`, input (b): a lower bound for a nonzero integral combination of logarithms of primes. The article takes it from
  E. M. Matveev, Izv. Math. 64 (2000), Corollary 2.3.

Neither is proved in this file, and neither is an axiom. A theorem of the project that uses input (a) has the instance
argument `[ExternalInput.Evertse]`, and one that uses input (b) has `[ExternalInput.Logarithms]`. These two classes have the
printed statement as their only field, so such an argument is a hypothesis written once and passed on by Lean. A theorem
with neither argument uses neither input.

The two lemmas after the definitions put the inputs in the form in which the proofs use them.
-/

set_option autoImplicit false

namespace MahlerEquations.ArticleI

open _root_.ArticleI _root_.ArticleI.Manuscript

/-- **Input (a)** (Section 3; Evertse). For `n ≥ 1`, a finite set `S` of primes and `0 < ε < 1`, there are only finitely many
tuples `(z_0, …, z_n)` of nonzero integers with greatest common divisor `1`, with `z_0 + ⋯ + z_n = 0`, without vanishing nonempty proper
subsum, and with `∏_i (|z_i| ∏_{p ∈ S} |z_i|_p) ≤ (max_i |z_i|)^{1-ε}`. -/
def EvertseCorollary : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ ε : ℝ, 0 < ε → ε < 1 →
    Set.Finite {z : Fin (n + 1) → ℤ | (∀ i, z i ≠ 0) ∧ (∀ k : ℕ, (∀ i, (k : ℤ) ∣ z i) → k = 1) ∧ ∑ i, z i = 0 ∧
      (∀ U : Finset (Fin (n + 1)), U.Nonempty → U ≠ Finset.univ → ∑ i ∈ U, z i ≠ 0) ∧
      ((∏ i, (|(z i : ℚ)| * ∏ p ∈ S, padicNorm p (z i)) : ℚ) : ℝ) ≤
        ((Finset.univ.sup fun i => (z i).natAbs : ℕ) : ℝ) ^ (1 - ε)}

/-- **Input (b)** (Section 3; linear forms in logarithms). For distinct primes `p_1, …, p_k` there is `C` such that
`|∑ b_i log p_i| ≥ B^{-C}` whenever this sum is nonzero, `b_i ∈ ℤ`, `|b_i| ≤ B` and `B ≥ 2`. -/
def LogarithmBound : Prop :=
  ∀ {k : ℕ} (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∃ C : ℝ, ∀ (b : Fin k → ℤ) (B : ℝ), 2 ≤ B → (∀ i, |(b i : ℝ)| ≤ B) →
      (∑ i, (b i : ℝ) * Real.log (p i)) ≠ 0 →
      B ^ (-C) ≤ |∑ i, (b i : ℝ) * Real.log (p i)|

/-! ### Input (a) in the form that is used -/

/-- For a nonzero integer `y`, the product `|y| ∏_(p ∈ S) |y|_p` is the part of `|y|` prime to `S`. -/
theorem outsideBandMass_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (y : ℤ) (hy : y ≠ 0) :
    |(y : ℚ)| * ∏ p ∈ S, padicNorm p (y : ℚ) = (outsideBandMass S y.natAbs : ℚ) := by
  classical
  have n0 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have habs : |(y : ℚ)| = (y.natAbs : ℚ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnorm : ∀ p ∈ S, padicNorm p (y : ℚ) = ((p : ℚ) ^ y.natAbs.factorization p)⁻¹ := by
    intro p hp
    have := Fact.mk (hS p hp)
    have e : padicNorm p (y : ℚ) = padicNorm p (y.natAbs : ℚ) := by
      rcases Int.natAbs_eq y with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, padicNorm.neg]
    rw [e, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast n0), padicValRat.of_nat,
      Nat.factorization_def _ (hS p hp), _root_.zpow_neg, _root_.zpow_natCast]
  have hsub : ∏ p ∈ S, ((p : ℚ) ^ y.natAbs.factorization p)⁻¹ =
      ∏ p ∈ y.natAbs.primeFactors with p ∈ S, ((p : ℚ) ^ y.natAbs.factorization p)⁻¹ := by
    rw [Finset.filter_mem_eq_inter]
    symm
    apply Finset.prod_subset Finset.inter_subset_right
    intro p hpS hnot
    have hpf : p ∉ y.natAbs.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨h, hpS⟩)
    have hz : y.natAbs.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hz, pow_zero, inv_one]
  have hA : ∏ p ∈ y.natAbs.primeFactors with p ∈ S, ((p : ℚ) ^ y.natAbs.factorization p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hn : (y.natAbs : ℚ) = ∏ p ∈ y.natAbs.primeFactors, (p : ℚ) ^ y.natAbs.factorization p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization n0]
    push_cast
    rfl
  unfold outsideBandMass
  rw [habs, Finset.prod_congr rfl hnorm, hsub, hn,
    ← Finset.prod_filter_mul_prod_filter_not y.natAbs.primeFactors (· ∈ S),
    Finset.prod_inv_distrib, mul_comm, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  push_cast
  rfl

/-- Input (a) in the form that the proofs use: the finiteness statement for a fixed number of summands. It has the
arguments of the theorem of the development that derives this statement from a subspace theorem. -/
theorem primitiveBandFiniteness_of_evertse (h : EvertseCorollary) (S : Alphabet) (hS : PrimeSet S) (n : ℕ) :
    PrimitiveBandFiniteness S (Fin n) := by
  intro θ h0 h1
  rcases n with _ | _ | n
  · exact Set.toFinite _
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro z ⟨hz, ⟨-, hs, -⟩, -, -⟩
    exact absurd (by simpa using hs) (hz 0)
  · have fin := h (n + 1) (Nat.le_add_left 1 n) S hS (1 - θ) (by linarith) (by linarith)
    rw [sub_sub_cancel] at fin
    refine fin.subset ?_
    rintro z ⟨hz, ⟨-, hs, hU⟩, hk, hm⟩
    refine ⟨hz, fun k d => hk k fun i => Int.natCast_dvd.mp (d i), hs,
      fun U hn ne => hU U (Finset.ssubset_univ_iff.mpr ne) hn, ?_⟩
    have mass : ((∏ i, (|(z i : ℚ)| * ∏ p ∈ S, padicNorm p (z i)) : ℚ) : ℝ) =
        ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) := by
      rw [Finset.prod_congr rfl fun i _ => outsideBandMass_eq S hS (z i) (hz i)]
      push_cast; rfl
    rw [mass]
    exact hm

/-! ### Input (b) in the form that is used -/

section
open Real Finset

/-- `log i = Σ_{q ∈ P} v_q(i) log q` for `i ≠ 0` and `P` containing the prime factors of `i`. -/
theorem log_eq_sum {i : ℕ} {P : Finset ℕ} (hP : i.primeFactors ⊆ P) :
    log (i : ℝ) = ∑ q ∈ P, (i.factorization q : ℝ) * log q := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ (by simpa using hP) _ (fun q _ => by simp)

/-- Input (b) for every finite set of integers `≥ 2` instead of a list of distinct primes: each integer is factored. -/
theorem logs_of_logarithmBound (h : LogarithmBound) (S : Finset ℕ) (hS : ∀ i ∈ S, 2 ≤ i) :
    ∃ A X : ℝ, 0 ≤ A ∧ I4Dispersa.External.Logs S A X := by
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

end

end MahlerEquations.ArticleI

namespace ExternalInput

/-- Input (a) as an instance argument. -/
class Evertse : Prop where
  /-- the statement of input (a) -/
  out : MahlerEquations.ArticleI.EvertseCorollary

/-- Input (b) as an instance argument. -/
class Logarithms : Prop where
  /-- the statement of input (b) -/
  out : MahlerEquations.ArticleI.LogarithmBound

/-- The form of input (a) that the proofs use: for a finite set `S` of primes and `n` summands, finitely many primitive minimal
zero sums whose parts prime to `S` have a product at most a power `< 1` of the height. -/
def MinimalTuples : Prop :=
  ∀ S : ArticleI.Alphabet, ArticleI.PrimeSet S → ∀ n : ℕ, ArticleI.Manuscript.PrimitiveBandFiniteness S (Fin n)

theorem minimalTuples [Evertse] : MinimalTuples :=
  MahlerEquations.ArticleI.primitiveBandFiniteness_of_evertse Evertse.out

end ExternalInput
