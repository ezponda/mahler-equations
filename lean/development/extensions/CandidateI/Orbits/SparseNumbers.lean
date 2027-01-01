import CandidateI.Orbits.Cocycles
import Mathlib

/-!
# Two algebraically independent numbers with a prescribed product

The numerical part of the proof of Proposition 17.2 of Article I. For an integer `b ≥ 2` the exponents `e_j`,
with `Q_j = 2^(e_j)`, and the fractions `num j / den j` are chosen by recursion: at step `j` the fraction of
index `j` becomes the fraction of index `j + 2` by adding `den (j+1) / (b^(Q_j) - 1)`, while the fraction of
index `j + 1` does not change. The even indices give the partial sums `x_j` of the paper, the odd ones the
partial sums `y_j`.

* `partial_eq`, `product_eq`: the partial sums of the three weights are `x_j`, `y_j` and `x_j y_j`.
* `eventually_zero`: a polynomial with integer coefficients that vanishes at `(x, y)` vanishes at
  `(x_j, y_j)` for all large `j`, by comparing the denominators with the tails.
* `independent`: `x` and `y` are algebraically independent, since the set of integer relations is closed under
  both partial derivatives (Rolle's theorem on the segments between consecutive partial sums).

The exponents grow at a definite rate, `e_(j+1) ≥ 2 e_j + 2`, instead of `log Q_j > (log Q_(j-1))^j`. This
suffices for the statement.
-/

set_option autoImplicit false
open Finset Filter Topology
open scoped Classical

namespace CandidateI.Orbits.SparseNumbers
noncomputable section

/-- Two fractions, the first of which is changed next, and a lower bound for the next exponent. -/
structure State where
  a : ℕ
  d : ℕ
  a' : ℕ
  d' : ℕ
  g : ℕ

def exponent (s : State) : ℕ := 2 * (s.a' + s.d') + 2 * s.g + 2

def next (b : ℕ) (s : State) : State :=
  ⟨s.a', s.d', s.a * (b ^ 2 ^ exponent s - 1) + s.d * s.d', s.d * (b ^ 2 ^ exponent s - 1), exponent s⟩

def state (b : ℕ) : ℕ → State
  | 0 => ⟨0, 1, 0, 1, 0⟩
  | j + 1 => next b (state b j)

variable (b : ℕ)

def num (j : ℕ) : ℕ := (state b j).a
def den (j : ℕ) : ℕ := (state b j).d
def exp (j : ℕ) : ℕ := exponent (state b j)
/-- `b^(Q_j) - 1`, `Q_j = 2^(exp j)`. -/
def mod (j : ℕ) : ℕ := b ^ 2 ^ exp b j - 1
/-- `Q_j / 2`. -/
def half (j : ℕ) : ℕ := 2 ^ (exp b j - 1)

theorem num_step (j : ℕ) : num b (j + 2) = num b j * mod b j + den b j * den b (j + 1) := rfl
theorem den_step (j : ℕ) : den b (j + 2) = den b j * mod b j := rfl
theorem exp_step (j : ℕ) : exp b (j + 1) = 2 * (num b (j + 2) + den b (j + 2)) + 2 * exp b j + 2 := rfl

theorem weight_le (j : ℕ) : 2 * (num b (j + 1) + den b (j + 1)) + 2 ≤ exp b j := by
  have e : exp b j = 2 * (num b (j + 1) + den b (j + 1)) + 2 * (state b j).g + 2 := rfl
  omega

theorem le_exp (j : ℕ) : j + 2 ≤ exp b j := by
  induction j with
  | zero => exact (Nat.le_add_left 2 _).trans (weight_le b 0)
  | succ j ih => rw [exp_step]; omega

theorem exp_strictMono : StrictMono (exp b) := strictMono_nat_of_lt_succ fun j => by rw [exp_step]; omega

theorem two_half (j : ℕ) : 2 ^ exp b j = 2 * half b j := by
  have h := le_exp b j
  rw [half, ← pow_succ', Nat.sub_add_cancel (by omega)]

theorem half_step (j : ℕ) : 2 * (2 ^ exp b j) ^ 2 ≤ half b (j + 1) := by
  rw [half, ← pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_right two_pos (by rw [exp_step]; omega)

theorem half_add (j i : ℕ) : half b j + i ≤ half b (j + i) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have h := half_step b (j + i)
    have p : 1 ≤ 2 ^ exp b (j + i) := Nat.one_le_two_pow
    have e := two_half b (j + i)
    have q : 2 ^ exp b (j + i) ≤ (2 ^ exp b (j + i)) ^ 2 := Nat.le_self_pow two_ne_zero _
    change half b j + (i + 1) ≤ half b (j + i + 1)
    omega

/-- `Q_0 + ⋯ + Q_(J-1)`. -/
def total (J : ℕ) : ℕ := ∑ j ∈ range J, 2 ^ exp b j

theorem total_le (J : ℕ) : total b (J + 1) ≤ 2 * 2 ^ exp b J := by
  induction J with
  | zero => simp only [total, zero_add, Finset.sum_range_one]; omega
  | succ J ih =>
    have e : total b (J + 1 + 1) = total b (J + 1) + 2 ^ exp b (J + 1) := Finset.sum_range_succ _ _
    have h : 2 * 2 ^ exp b J ≤ 2 ^ exp b (J + 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right two_pos (exp_strictMono b J.lt_succ_self)
    omega

theorem growth {N j : ℕ} (h : N ≤ j) : N * total b (j + 1) + j ≤ half b (j + 1) := by
  refine le_trans ?_ (half_step b j)
  have t := total_le b j
  have q : j ≤ 2 ^ exp b j := ((Nat.le_add_right j 2).trans (le_exp b j)).trans Nat.lt_two_pow_self.le
  have q' : 1 ≤ 2 ^ exp b j := Nat.one_le_two_pow
  set Q := 2 ^ exp b j
  calc N * total b (j + 1) + j ≤ j * (2 * Q) + j * 1 := by
        rw [mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul h t) _
    _ ≤ 2 * Q ^ 2 := by
        rcases q.lt_or_eq with lt | eq
        · nlinarith
        · exfalso
          have := ((Nat.lt_add_of_pos_right (n := j) two_pos).trans_le (le_exp b j)).trans
            (Nat.lt_two_pow_self (n := exp b j))
          omega

section Bounds
variable {b} (hb : 2 ≤ b)
include hb

theorem mod_pos (j : ℕ) : 0 < mod b j := by
  have h : 1 < b ^ 2 ^ exp b j := Nat.one_lt_pow (pow_pos two_pos _).ne' hb
  exact Nat.sub_pos_of_lt h

theorem den_pos (j : ℕ) : 0 < den b j := by
  have main : ∀ j, 0 < den b j ∧ 0 < den b (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨Nat.one_pos, Nat.one_pos⟩
    | succ j ih => exact ⟨ih.2, by rw [den_step]; exact Nat.mul_pos ih.1 (mod_pos hb j)⟩
  exact (main j).1

omit hb in
theorem den_mul_le (J : ℕ) : den b J * den b (J + 1) ≤ b ^ total b J := by
  induction J with
  | zero => exact le_rfl
  | succ J ih =>
    have e : total b (J + 1) = total b J + 2 ^ exp b J := Finset.sum_range_succ _ _
    rw [den_step, e, pow_add]
    calc den b (J + 1) * (den b J * mod b J) = den b J * den b (J + 1) * mod b J := by ring
      _ ≤ _ := Nat.mul_le_mul ih (Nat.sub_le _ _)

/-- The fraction of index `j`. -/
def frac (b j : ℕ) : ℝ := (num b j : ℝ) / den b j

theorem frac_step (j : ℕ) : frac b (j + 2) = frac b j + (den b (j + 1) : ℝ) / mod b j := by
  have h1 : (den b j : ℝ) ≠ 0 := by exact_mod_cast (den_pos hb j).ne'
  have h2 : (mod b j : ℝ) ≠ 0 := by exact_mod_cast (mod_pos hb j).ne'
  rw [frac, frac, num_step, den_step]
  push_cast
  field_simp

/-- The first two weights at `Q_j`: `den (j+1)` for one parity of `j` and `0` for the other one. -/
def weight (b : ℕ) (i : Fin 2) (j : ℕ) : ℕ := if j % 2 = i.val then den b (j + 1) else 0

omit hb in
theorem weight_bound (i : Fin 2) (j : ℕ) : 2 * weight b i j ≤ exp b j := by
  have h := weight_le b j
  unfold weight
  split_ifs <;> omega

/-- The partial sums. -/
def part (b : ℕ) (i : Fin 2) (J : ℕ) : ℝ := ∑ j ∈ range J, (weight b i j : ℝ) / mod b j

omit hb in
theorem part_succ (i : Fin 2) (J : ℕ) : part b i (J + 1) = part b i J + (weight b i J : ℝ) / mod b J :=
  Finset.sum_range_succ _ _

theorem partial_eq (i : Fin 2) (J : ℕ) :
    part b i J = if J % 2 = i.val then frac b J else frac b (J + 1) := by
  have hi := i.2
  induction J with
  | zero =>
    have z : frac b 0 = 0 := by simp [frac, num, state]
    have z' : frac b 1 = 0 := by simp [frac, num, state, next]
    rw [zero_add, z, z', ite_self]
    exact Finset.sum_range_zero _
  | succ J ih =>
    rw [part_succ, ih, weight]
    by_cases h : J % 2 = i.val
    · have h' : ¬ (J + 1) % 2 = i.val := by omega
      simp only [h, h', ↓reduceIte]
      rw [show J + 1 + 1 = J + 2 from rfl, frac_step hb]
    · have h' : (J + 1) % 2 = i.val := by omega
      simp only [h, h', ↓reduceIte, Nat.cast_zero, zero_div, add_zero]

/-- The partial sums of the third weight are the products of the other two. -/
theorem product_eq (J : ℕ) :
    ∑ j ∈ range J, (num b (j + 1) : ℝ) / mod b j = part b 0 J * part b 1 J := by
  have h : part b 0 J * part b 1 J = frac b J * frac b (J + 1) := by
    rw [partial_eq hb, partial_eq hb]
    rcases Nat.mod_two_eq_zero_or_one J with h | h
    · simp [h]
    · simp [h, mul_comm]
  rw [h]
  clear h
  induction J with
  | zero => simp [frac, num, state]
  | succ J ih =>
    have h1 : (den b (J + 1) : ℝ) ≠ 0 := by exact_mod_cast (den_pos hb (J + 1)).ne'
    have e : frac b (J + 1) * den b (J + 1) = num b (J + 1) := div_mul_cancel₀ _ h1
    rw [Finset.sum_range_succ, ih, show J + 1 + 1 = J + 2 from rfl, frac_step hb, ← e]
    ring

/-! ### Tails -/

theorem term_le {c j : ℕ} (hc : c ≤ exp b j) : (c : ℝ) / mod b j ≤ 4 / (b : ℝ) ^ half b j := by
  have b1 : (1 : ℝ) < b := by exact_mod_cast hb
  have b0 : (0 : ℝ) < b := by linarith
  have pos : (0 : ℝ) < (b : ℝ) ^ half b j := pow_pos b0 _
  have hm : (mod b j : ℝ) = (b : ℝ) ^ half b j * (b : ℝ) ^ half b j - 1 := by
    rw [mod, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), two_half, two_mul, pow_add]
    push_cast
    ring
  have hc' : (c : ℝ) ≤ 2 * (b : ℝ) ^ half b j := by
    have h1 : c ≤ 2 * half b j := by
      rw [← two_half]
      exact hc.trans Nat.lt_two_pow_self.le
    have h2 : half b j ≤ b ^ half b j := (Nat.lt_pow_self (by omega)).le
    exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
  have big : (2 : ℝ) ≤ (b : ℝ) ^ half b j := by
    have h : (b : ℝ) ^ 1 ≤ (b : ℝ) ^ half b j := pow_le_pow_right₀ b1.le Nat.one_le_two_pow
    rw [pow_one] at h
    exact le_trans (by exact_mod_cast hb) h
  have mpos : (0 : ℝ) < mod b j := by exact_mod_cast mod_pos hb j
  rw [div_le_div_iff₀ mpos pos, hm]
  nlinarith

theorem shifted_le {c : ℕ → ℕ} (hc : ∀ j, c j ≤ exp b j) (J i : ℕ) :
    (c (i + J) : ℝ) / mod b (i + J) ≤ 4 / (b : ℝ) ^ half b J * (1 / 2) ^ i := by
  have b1 : (1 : ℝ) < b := by exact_mod_cast hb
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine (term_le hb (hc _)).trans ?_
  have h : (b : ℝ) ^ half b J * 2 ^ i ≤ (b : ℝ) ^ half b (i + J) := by
    calc (b : ℝ) ^ half b J * 2 ^ i ≤ (b : ℝ) ^ half b J * (b : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ two_pos.le b2 i) (pow_pos (by linarith) _).le
      _ = (b : ℝ) ^ (half b J + i) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ b1.le (by rw [add_comm i J]; exact half_add b J i)
  have p : (0 : ℝ) < (b : ℝ) ^ half b J := pow_pos (by linarith) _
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos p (pow_pos two_pos i)) h

theorem summable {c : ℕ → ℕ} (hc : ∀ j, c j ≤ exp b j) : Summable fun j => (c j : ℝ) / mod b j :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => by simpa using shifted_le hb hc 0 j)
    ((summable_geometric_two).mul_left _)

theorem tail_le {c : ℕ → ℕ} (hc : ∀ j, c j ≤ exp b j) (J : ℕ) :
    |∑' j, (c j : ℝ) / mod b j - ∑ j ∈ range J, (c j : ℝ) / mod b j| ≤ 8 / (b : ℝ) ^ half b J := by
  have h := (hasSum_nat_add_iff' J).mpr (summable hb hc).hasSum
  rw [abs_of_nonneg (h.nonneg fun _ => by positivity)]
  refine (hasSum_le (shifted_le hb hc J) h (hasSum_geometric_two.mul_left _)).trans_eq ?_
  ring

/-- The numbers `x` and `y`. -/
def limit (b : ℕ) (i : Fin 2) : ℝ := ∑' j, (weight b i j : ℝ) / mod b j

theorem tendsto_part (i : Fin 2) : Tendsto (part b i) atTop (𝓝 (limit b i)) :=
  (summable hb fun j => by have := weight_bound (b := b) i j; omega).hasSum.tendsto_sum_nat

/-- The sum of the third weight is `x y`. -/
theorem product_limit : HasSum (fun j => (num b (j + 1) : ℝ) / mod b j) (limit b 0 * limit b 1) := by
  have s := (summable hb (c := fun j => num b (j + 1)) fun j => by have := weight_le b j; omega).hasSum
  have h1 := s.tendsto_sum_nat
  have h2 := (tendsto_part hb 0).mul (tendsto_part hb 1)
  rw [← tendsto_nhds_unique h1 (h2.congr fun J => (product_eq hb J).symm)]
  exact s

/-! ### Integer polynomials at the partial sums -/

omit hb in
/-- The common denominator of a polynomial value. -/
theorem exists_integer {n : Type*} [Fintype n] {N M : ℕ} {P : MvPolynomial n ℤ} (hP : Cocycles.Low (N + 1) P)
    {x : n → ℝ} (hx : ∀ i, ∃ m : ℤ, (M : ℝ) * x i = m) :
    ∃ m : ℤ, (M : ℝ) ^ N * MvPolynomial.aeval x P = m := by
  choose z hz using hx
  refine ⟨∑ m ∈ P.support, P.coeff m * (M : ℤ) ^ (N - m.degree) * ∏ i, z i ^ m i, ?_⟩
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun m hm => ?_
  have le : m.degree ≤ N := by
    by_contra! lt
    exact MvPolynomial.mem_support_iff.mp hm (hP m lt)
  have e : ∏ i, (z i : ℝ) ^ m i = (M : ℝ) ^ m.degree * ∏ i, x i ^ m i := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← hz, mul_pow]
  rw [e, ← Nat.sub_add_cancel le, pow_add, Nat.add_sub_cancel]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

omit hb in
theorem contDiff_aeval {n : Type*} [Fintype n] (P : MvPolynomial n ℤ) :
    ContDiff ℝ 1 fun v : n → ℝ => MvPolynomial.aeval v P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (contDiff_apply ℝ ℝ i)

omit hb in
theorem hasDerivAt_update {n : Type*} [DecidableEq n] (P : MvPolynomial n ℤ) (v : n → ℝ) (i : n) (t : ℝ) :
    HasDerivAt (fun t => MvPolynomial.aeval (Function.update v i t) P)
      (MvPolynomial.aeval (Function.update v i t) (MvPolynomial.pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero] using hasDerivAt_const t _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t => Function.update v i t j)
        (MvPolynomial.aeval (Function.update v i t) (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial n ℤ)))
        t := by
      by_cases h : j = i
      · subst h
        simp only [MvPolynomial.pderiv_X_self, map_one, Function.update_self]
        exact hasDerivAt_id t
      · simpa only [MvPolynomial.pderiv_X_of_ne h, map_zero, Function.update_of_ne h] using
          hasDerivAt_const t (v j)
    have m := hp.mul hj
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, map_add]
    exact m

/-- **Exact vanishing.** An integer polynomial that vanishes at `(x, y)` vanishes at all partial sums of large
index. -/
theorem eventually_zero {P : MvPolynomial (Fin 2) ℤ} (zero : MvPolynomial.aeval (limit b) P = 0) :
    ∀ᶠ J in atTop, MvPolynomial.aeval (fun i => part b i J) P = 0 := by
  obtain ⟨N', low⟩ := Cocycles.exists_low P
  have low := low.mono N'.le_succ
  obtain ⟨L, t, ht, lip⟩ := (contDiff_aeval P).locallyLipschitz (limit b)
  have near : ∀ᶠ J in atTop, (fun i => part b i J) ∈ t :=
    (tendsto_pi_nhds.mpr (tendsto_part hb)).eventually_mem ht
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (8 * (L : ℝ)) one_lt_two
  filter_upwards [near, eventually_ge_atTop (max N' A + 1)] with J hJ large
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  have hN : N' ≤ j := by omega
  have hAj : A ≤ j := by omega
  have b1 : (1 : ℝ) < b := by exact_mod_cast hb
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set M := den b (j + 1) * den b (j + 1 + 1) with hM
  have clear (i : Fin 2) : ∃ m : ℤ, (M : ℝ) * part b i (j + 1) = m := by
    have h1 : (den b (j + 1) : ℝ) ≠ 0 := by exact_mod_cast (den_pos hb _).ne'
    have h2 : (den b (j + 1 + 1) : ℝ) ≠ 0 := by exact_mod_cast (den_pos hb _).ne'
    rw [partial_eq hb]
    split_ifs
    · refine ⟨num b (j + 1) * den b (j + 1 + 1), ?_⟩
      rw [hM, frac]
      push_cast
      field_simp
    · refine ⟨num b (j + 1 + 1) * den b (j + 1), ?_⟩
      rw [hM, frac]
      push_cast
      field_simp
  obtain ⟨m, hm⟩ := exists_integer low clear
  have Mpos : (0 : ℝ) < M := by exact_mod_cast Nat.mul_pos (den_pos hb _) (den_pos hb _)
  by_contra ne
  have m0 : m ≠ 0 := fun h => by
    rw [h, Int.cast_zero] at hm
    exact (mul_ne_zero (pow_pos Mpos _).ne' ne) hm
  have one : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs m0
  have hbpos : (0 : ℝ) < (b : ℝ) ^ half b (j + 1) := pow_pos (by linarith) _
  have upper : |MvPolynomial.aeval (fun i => part b i (j + 1)) P| ≤ L * (8 / (b : ℝ) ^ half b (j + 1)) := by
    have h := lip.dist_le_mul _ hJ _ (mem_of_mem_nhds ht)
    rw [zero, dist_zero_right, Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [dist_comm, Real.dist_eq]
    exact tail_le hb (fun j => by have := weight_bound (b := b) i j; omega) (j + 1)
  have size : (M : ℝ) ^ N' * (b : ℝ) ^ j ≤ (b : ℝ) ^ half b (j + 1) := by
    have h : (M : ℝ) ≤ (b : ℝ) ^ total b (j + 1) := by exact_mod_cast den_mul_le (b := b) (j + 1)
    calc (M : ℝ) ^ N' * (b : ℝ) ^ j ≤ ((b : ℝ) ^ total b (j + 1)) ^ N' * (b : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Mpos.le h _) (pow_pos (by linarith) _).le
      _ = (b : ℝ) ^ (N' * total b (j + 1) + j) := by rw [← pow_mul, ← pow_add, mul_comm N']
      _ ≤ _ := pow_le_pow_right₀ b1.le (growth b hN)
  have two : (8 * (L : ℝ)) < (b : ℝ) ^ j :=
    hA.trans_le ((pow_le_pow_right₀ one_le_two hAj).trans (pow_le_pow_left₀ two_pos.le b2 j))
  have final : |(m : ℝ)| * (b : ℝ) ^ j ≤ 8 * L := by
    rw [← hm, abs_mul, abs_of_pos (pow_pos Mpos _)]
    have step : (M : ℝ) ^ N' * |MvPolynomial.aeval (fun i => part b i (j + 1)) P| * (b : ℝ) ^ j ≤
        (M : ℝ) ^ N' * (b : ℝ) ^ j * (L * (8 / (b : ℝ) ^ half b (j + 1))) := by
      calc _ = (M : ℝ) ^ N' * (b : ℝ) ^ j * |MvPolynomial.aeval (fun i => part b i (j + 1)) P| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left upper
          (mul_pos (pow_pos Mpos _) (pow_pos (by linarith) _)).le
    refine step.trans ((mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_)
    field_simp
  have pj : (0 : ℝ) < (b : ℝ) ^ j := pow_pos (by linarith) _
  nlinarith

/-- The integer relations of `(x, y)` are closed under partial derivatives. -/
theorem pderiv_zero {P : MvPolynomial (Fin 2) ℤ} (zero : MvPolynomial.aeval (limit b) P = 0) (i : Fin 2) :
    MvPolynomial.aeval (limit b) (MvPolynomial.pderiv i P) = 0 := by
  have hi := i.2
  have sub : Tendsto (fun n => 2 * n + i.val) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + i.val)) tendsto_id
  have ev := sub.eventually ((eventually_zero hb zero).and
    ((tendsto_add_atTop_nat 1).eventually (eventually_zero hb zero)))
  have mid : ∀ᶠ n in atTop, ∃ c ∈ Set.Icc (part b i (2 * n + i.val)) (part b i (2 * n + i.val + 1)),
      MvPolynomial.aeval (Function.update (fun i' => part b i' (2 * n + i.val)) i c)
        (MvPolynomial.pderiv i P) = 0 := by
    filter_upwards [ev] with n hn
    set J := 2 * n + i.val with hJ
    have parity : J % 2 = i.val := by omega
    have lt : part b i J < part b i (J + 1) := by
      rw [part_succ, weight, ite_eq_left parity]
      have h1 : (0 : ℝ) < den b (J + 1) := by exact_mod_cast den_pos hb _
      have h2 : (0 : ℝ) < mod b J := by exact_mod_cast mod_pos hb _
      linarith [div_pos h1 h2]
    have start : Function.update (fun i' => part b i' J) i (part b i J) = fun i' => part b i' J :=
      Function.update_eq_self i _
    have stop : Function.update (fun i' => part b i' J) i (part b i (J + 1)) = fun i' => part b i' (J + 1) := by
      funext i'
      by_cases h : i' = i
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h, part_succ, weight, ite_eq_right, Nat.cast_zero, zero_div, add_zero]
        rw [parity]
        exact fun e => h (Fin.ext e.symm)
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero lt
      (fun t _ => (hasDerivAt_update P (fun i' => part b i' J) i t).continuousAt.continuousWithinAt)
      (by rw [start, stop, hn.1, hn.2]) (fun t _ => hasDerivAt_update P (fun i' => part b i' J) i t)
    exact ⟨c, Set.Ioo_subset_Icc_self hc, hc'⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp mid
  choose! c hc hz using hn₀
  have lim_c : Tendsto c atTop (𝓝 (limit b i)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_part hb i).comp sub)
      ((tendsto_part hb i).comp ((tendsto_add_atTop_nat 1).comp sub)) ?_ ?_
    · filter_upwards [eventually_ge_atTop n₀] with n hn using (hc n hn).1
    · filter_upwards [eventually_ge_atTop n₀] with n hn using (hc n hn).2
  have lim : Tendsto (fun n => Function.update (fun i' => part b i' (2 * n + i.val)) i (c n)) atTop
      (𝓝 (limit b)) := by
    refine tendsto_pi_nhds.mpr fun i' => ?_
    by_cases h : i' = i
    · subst h
      simpa only [Function.update_self] using lim_c
    · simpa only [Function.update_of_ne h, Function.comp_def] using (tendsto_part hb i').comp sub
  have cont := ((contDiff_aeval (MvPolynomial.pderiv i P)).continuous.tendsto (limit b)).comp lim
  refine tendsto_nhds_unique cont (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n₀] with n hn using (hz n hn).symm

/-- `x` and `y` are algebraically independent. -/
theorem independent : AlgebraicIndependent ℤ (limit b) := by
  rw [algebraicIndependent_iff]
  refine Cocycles.eq_zero_of_pderiv_closed {P | MvPolynomial.aeval (limit b) P = 0}
    (fun P hP i => pderiv_zero hb hP i) fun a ha => ?_
  have h : MvPolynomial.aeval (limit b) (MvPolynomial.C a) = 0 := ha
  rw [MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast] at h
  exact_mod_cast h

omit hb in
/-- The weights are at most `log Q_j`. -/
theorem weight_le_log {c j : ℕ} (hc : 2 * c ≤ exp b j) : (c : ℝ) ≤ Real.log ((2 ^ exp b j : ℕ) + 2) := by
  have l : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h : (exp b j : ℝ) * Real.log 2 ≤ Real.log ((2 ^ exp b j : ℕ) + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have h' : 2 * (c : ℝ) ≤ exp b j := by exact_mod_cast hc
  nlinarith

end Bounds

end
end CandidateI.Orbits.SparseNumbers
