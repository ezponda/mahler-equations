import ArticleOne.BAnalytic
import CandidateI.Trace.Cover
import CandidateI.Opening.Divisors
import CandidateI.Text.RotatedCoefficients

/-!
# Article I, Section 17.3: `F_{2,3,5}` is not a valuation weight series, even after a rational shift

`F_{2,3,5}` is the solution of `F - V_2 F - V_3 F - V_5 F = z/(1 - z)` with `F(0) = 0`, and `f_a = ∑_{n ≥ 1} a(n) z^n` for a weight `a` of the form (W).

* `large_coefficient`: the coefficient of `z^{30^j}` in `F_{2,3,5}` is at least `(3j)!/(j!)^3`.
* `small_weight`: every weight is `O(j^D)` at `n = 30^j`.
* `not_rational`, `not_weight`: `F_{2,3,5} - f_a` is not rational, and `F_{2,3,5}` is not a series `f_a`.

The proof of `not_rational` replaces the uniqueness of exponential polynomials in the article by this remark. For every `R` there is a `T` with
`c_{m+T} = c_m` for `1 ≤ m ≤ R`, where `c_n` are the coefficients of `F_{2,3,5} - f_a`. If the series is rational, then `c_n` satisfies a linear
recurrence of fixed length for large `n`. So for `R` large the equality holds for all large `m`, and the `c_n` are bounded.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I6B Finset MvPolynomial
open CandidateI.Trace.Cover
open scoped Classical Nat

namespace CandidateI.Text.NotAWeight
noncomputable section

/-- `F` is the solution `F_{2,3,5}`: `F(0) = 0` and `F - V_2 F - V_3 F - V_5 F = z/(1 - z)`. -/
def IsF235 (F : Series) : Prop :=
  PowerSeries.constantCoeff F = 0 ∧ F - V 2 F - V 3 F - V 5 F = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹

variable {S : Alphabet} {M b D : ℕ} {F : Series}

/-- `f_a = ∑_{n ≥ 1} a(n) z^n`. -/
def weightSeries (a : Weight S M b D) : Series := PowerSeries.mk a.seq

/-! ### The coefficients of `F_{2,3,5}` -/

theorem isF (hF : IsF235 F) : RotatedCoefficients.IsF three 1 F := by
  refine ⟨hF.1, ?_⟩
  have op : RotatedCoefficients.operator three ^ 1 = 1 - X p2 - X p3 - X p5 := by
    rw [pow_one, RotatedCoefficients.operator, sum_three]
    simp only [map_one, one_mul]
    ring
  rw [op, opSub, opSub, opSub, opOne, opVar, opVar, opVar]
  exact hF.2.trans CandidateI.Opening.unitSeries_eq.symm

/-- The coefficient of `z^n` is the number of ordered factorizations into `2`, `3`, `5` of the divisors of `n`. -/
theorem coefficient (hF : IsF235 F) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n F = ((∑ y ∈ Icc 0 (RotatedCoefficients.exponents three n), Nat.multinomial univ y : ℕ) : K) := by
  rw [RotatedCoefficients.coefficient_sum three_prime (isF hF) hn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RotatedCoefficients.coeff_inversePower, Nat.add_sub_cancel_left, Nat.choose_self, one_mul]

theorem exponents_thirty (j : ℕ) (p : three) : RotatedCoefficients.exponents three (30 ^ j) p = j := by
  have e : 30 ^ j = index three (Finsupp.equivFunOnFinite.symm fun _ => j) * 1 := by
    change _ = (∏ q : three, (q : ℕ) ^ j) * 1
    rw [Finset.prod_pow, three_univ, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
    norm_num
  rw [e, RotatedCoefficients.exponents_index three_prime _ ⟨one_pos, fun q => (three_prime q q.2).not_dvd_one⟩]
  rfl

/-- **Section 17.3**: "The coefficient of `z^{30^j}` in `F_{2,3,5}` is at least `(3j)!/(j!)^3`." It is a natural number. Uses: none. -/
theorem large_coefficient (hF : IsF235 F) (j : ℕ) : ∃ m : ℕ, PowerSeries.coeff (30 ^ j) F = m ∧ (3 * j)! / j ! ^ 3 ≤ m := by
  refine ⟨_, coefficient hF (pow_pos (by norm_num) j), ?_⟩
  set x := RotatedCoefficients.exponents three (30 ^ j)
  have term : Nat.multinomial univ x = (3 * j)! / j ! ^ 3 := by
    rw [Nat.multinomial, Finset.sum_congr rfl fun p _ => exponents_thirty j p,
      Finset.prod_congr rfl fun p _ => congrArg Nat.factorial (exponents_thirty j p), Finset.sum_const, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
    rfl
  rw [← term]
  exact Finset.single_le_sum (f := fun y : three →₀ ℕ => Nat.multinomial univ y) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨Finsupp.le_def.mpr fun _ => Nat.zero_le _, le_rfl⟩)

theorem exponential (j : ℕ) : 2 ^ j ≤ (3 * j)! / j ! ^ 3 := by
  rw [Nat.le_div_iff_mul_le (pow_pos (Nat.factorial_pos j) 3)]
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (3 * (j + 1))! = (3 * j + 3) * ((3 * j + 2) * ((3 * j + 1) * (3 * j)!)) := by
      rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h : 2 * (j + 1) ^ 3 ≤ (3 * j + 3) * ((3 * j + 2) * (3 * j + 1)) := by
      nlinarith [Nat.zero_le j, Nat.zero_le (j ^ 2), Nat.zero_le (j ^ 3)]
    rw [e, Nat.factorial_succ]
    calc 2 ^ (j + 1) * ((j + 1) * j !) ^ 3 = 2 * (j + 1) ^ 3 * (2 ^ j * j ! ^ 3) := by ring
      _ ≤ (3 * j + 3) * ((3 * j + 2) * (3 * j + 1)) * (3 * j)! := Nat.mul_le_mul h ih
      _ = _ := by ring

/-! ### The size of a weight at `30^j` -/

theorem evaluation_bound (P : MvPolynomial S K) (l : P.totalDegree ≤ D) {B : ℝ} (hB : 1 ≤ B) (x : S → ℕ) (hx : ∀ g, (x g : ℝ) ≤ B) :
    ‖embed (eval (fun g : S => (x g : K)) P)‖ ≤ mass P * B ^ D := by
  change _ ≤ (∑ m ∈ P.support, ‖embed (P.coeff m)‖) * B ^ D
  rw [eval_eq, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [map_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [map_prod, norm_prod]
  calc ∏ i ∈ m.support, ‖embed ((x i : K) ^ m i)‖ ≤ ∏ i ∈ m.support, B ^ m i := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hx i) _
    _ ≤ B ^ D := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ hB ((le_totalDegree hm).trans l)

theorem valuation_thirty (g j : ℕ) : padicValNat g (30 ^ j) ≤ 5 * j := by
  refine (padicValNat_le_nat_log _).trans ?_
  rcases Nat.lt_or_ge 1 g with h | h
  · calc Nat.log g (30 ^ j) ≤ Nat.log 2 (30 ^ j) := Nat.log_anti_left one_lt_two h
      _ ≤ Nat.log 2 (2 ^ (5 * j)) := Nat.log_mono_right (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j)
      _ = 5 * j := Nat.log_pow one_lt_two _
  · rw [Nat.log_of_left_le_one h]
    exact Nat.zero_le _

/-- **Section 17.3**: "every weight (W) is `O(j^D)` at `n = 30^j`", in the given complex embedding. Uses: none. -/
theorem small_weight (a : Weight S M b D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j → ‖embed (a.seq (30 ^ j))‖ ≤ C * (j : ℝ) ^ D := by
  have pos (P : MvPolynomial S K) : 0 ≤ mass P := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have total : 0 ≤ a.massBound := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pos _
  have bound (r τ) : mass (a.A r τ) ≤ a.massBound :=
    (Finset.single_le_sum (f := fun t => mass (a.A r t)) (fun _ _ => pos _) (Finset.mem_univ τ)).trans
      (Finset.single_le_sum (f := fun j => ∑ t, mass (a.A j t)) (fun _ _ => Finset.sum_nonneg fun _ _ => pos _) (Finset.mem_univ r))
  refine ⟨a.massBound * 5 ^ D, by positivity, fun j hj => ?_⟩
  have ne : 30 ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [Weight.seq, ite_eq_right ne, mul_assoc, ← mul_pow]
  refine (evaluation_bound _ (a.bound _ _) (B := 5 * (j : ℝ)) (by linarith) (fun g : S => ν (30 ^ j) g) fun g => ?_).trans
    (mul_le_mul_of_nonneg_right (bound _ _) (by positivity))
  exact_mod_cast valuation_thirty g.val j

/-! ### The coefficients along a progression -/

/-- Adding a multiple of `g^m` to `m` does not change the valuation at `g`. -/
theorem same_valuation {g m T : ℕ} (hg : 1 < g) (hm : 0 < m) (h : g ^ m ∣ T) : padicValNat g (m + T) = padicValNat g m := by
  have iff {n k : ℕ} (hn : n ≠ 0) : g ^ k ∣ n ↔ k ≤ padicValNat g n := padicValNat_dvd_iff_le_of_ne_one hg.ne' hn
  have not : ¬ g ^ m ∣ m := fun d => absurd (Nat.le_of_dvd hm d) (not_le.mpr (Nat.lt_pow_self hg))
  have sum : m + T ≠ 0 := by omega
  have small {k : ℕ} (hk : k < m) : g ^ k ∣ T := (pow_dvd_pow g hk.le).trans h
  refine le_antisymm ?_ ?_
  · have d := (iff sum).mpr le_rfl
    have lt : padicValNat g (m + T) < m := by
      by_contra! ge
      exact not ((Nat.dvd_add_left h).mp ((pow_dvd_pow g ge).trans d))
    exact (iff hm.ne').mp ((Nat.dvd_add_left (small lt)).mp d)
  · have d := (iff hm.ne').mpr le_rfl
    have lt : padicValNat g m < m := by
      by_contra! ge
      exact not ((pow_dvd_pow g ge).trans d)
    exact (iff sum).mp ((Nat.dvd_add_left (small lt)).mpr d)

theorem seq_eq (a : Weight S M b D) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (mod : n % M = m % M)
    (val : ∀ g : S, padicValNat g.val n = padicValNat g.val m) : a.seq n = a.seq m := by
  have val' : ∀ g : S, ν n g = ν m g := val
  rw [Weight.seq, Weight.seq, ite_eq_right hn, ite_eq_right hm]
  simp only [mod, val']

/-- For every `R` there is a `T > 0` such that the coefficients of `F_{2,3,5} - f_a` at `m` and at `m + T` are equal for `1 ≤ m ≤ R`. -/
theorem frozen (hF : IsF235 F) (hS : PrimeSet S) (a : Weight S M b D) (R : ℕ) :
    ∃ T : ℕ, 0 < T ∧ ∀ m, 0 < m → m ≤ R → PowerSeries.coeff (m + T) (F - weightSeries a) = PowerSeries.coeff m (F - weightSeries a) := by
  let Q : ℕ := 30 * ∏ g ∈ S, g
  have Q0 : 0 < Q := Nat.mul_pos (by norm_num) (Finset.prod_pos fun g hg => (hS g hg).pos)
  refine ⟨M * Q ^ R, Nat.mul_pos a.indexPos (pow_pos Q0 R), fun m hm le => ?_⟩
  have same {g : ℕ} (hg : 1 < g) (d : g ∣ Q) : padicValNat g (m + M * Q ^ R) = padicValNat g m :=
    same_valuation hg hm (((pow_dvd_pow_of_dvd d m).trans (pow_dvd_pow Q le)).trans (Dvd.intro_left M rfl))
  have hn : 0 < m + M * Q ^ R := Nat.add_pos_left hm _
  have left : PowerSeries.coeff (m + M * Q ^ R) F = PowerSeries.coeff m F := by
    have e : RotatedCoefficients.exponents three (m + M * Q ^ R) = RotatedCoefficients.exponents three m := by
      ext p
      have hp := three_prime p p.2
      have d : (p : ℕ) ∣ 30 := by rcases three_cases p with rfl | rfl | rfl <;> norm_num
      change (m + M * Q ^ R).factorization p = m.factorization p
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      exact same hp.one_lt (d.trans (Dvd.intro _ rfl))
    rw [coefficient hF hn, coefficient hF hm, e]
  have right : a.seq (m + M * Q ^ R) = a.seq m :=
    seq_eq a hm.ne' hn.ne' (Nat.add_mul_mod_self_left m M _) fun g =>
      same (hS g g.2).one_lt ((Finset.dvd_prod_of_mem (fun x => x) g.2).trans (Dvd.intro_left 30 rfl))
  rw [map_sub, map_sub, left, weightSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, right]

/-! ### Rational series -/

/-- Let `g` be rational. If for every `R` the coefficients of `g` at `m` and at `m + T` are equal for `1 ≤ m ≤ R` and some `T > 0`, then the
coefficients are periodic from some index on. -/
theorem eventually_periodic {g : Series} (rat : g ∈ rational)
    (froz : ∀ R, ∃ T : ℕ, 0 < T ∧ ∀ m, 0 < m → m ≤ R → PowerSeries.coeff (m + T) g = PowerSeries.coeff m g) :
    ∃ n₀ T : ℕ, 0 < T ∧ ∀ m, n₀ ≤ m → PowerSeries.coeff (m + T) g = PowerSeries.coeff m g := by
  obtain ⟨N, B, hB, eq⟩ := rat
  have b0 : B.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  let r := B.natDegree
  let n₀ := N.natDegree + 1
  have recurrence (n : ℕ) (hn : n₀ + r ≤ n) : ∑ k ∈ range (r + 1), B.coeff k * PowerSeries.coeff (n - k) g = 0 := by
    have h := congrArg (PowerSeries.coeff n) eq
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (show N.natDegree < n by omega), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    rw [← h]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun k hk => ?_) fun k _ => ?_
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      change PowerSeries.coeff k (B : Series) * _ = 0
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (show B.natDegree < k by omega), zero_mul]
    · change _ = PowerSeries.coeff k (B : Series) * PowerSeries.coeff (n - k) g
      rw [Polynomial.coeff_coe]
  obtain ⟨T, hT, start⟩ := froz (n₀ + r)
  refine ⟨n₀, T, hT, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases Nat.lt_or_ge (n₀ + r) m with big | small
  · have h1 := recurrence (m + T) (by omega)
    have h2 := recurrence m big.le
    rw [Finset.sum_range_succ'] at h1 h2
    have same : ∑ k ∈ range r, B.coeff (k + 1) * PowerSeries.coeff (m + T - (k + 1)) g =
        ∑ k ∈ range r, B.coeff (k + 1) * PowerSeries.coeff (m - (k + 1)) g := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [show m + T - (k + 1) = m - (k + 1) + T by omega, ih (m - (k + 1)) (by omega) (by omega)]
    rw [same] at h1
    exact mul_left_cancel₀ b0 (add_left_cancel (h1.trans h2.symm))
  · exact start m (by omega) small

/-- A sequence that is periodic from some index on is bounded there. -/
theorem bounded {c : ℕ → K} {n₀ T : ℕ} (hT : 0 < T) (periodic : ∀ m, n₀ ≤ m → c (m + T) = c m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, n₀ ≤ m → ‖embed (c m)‖ ≤ C := by
  refine ⟨∑ i ∈ range T, ‖embed (c (n₀ + i))‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases Nat.lt_or_ge m (n₀ + T) with h | h
  · have le := Finset.single_le_sum (f := fun i => ‖embed (c (n₀ + i))‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (show m - n₀ < T by omega))
    rwa [Nat.add_sub_cancel' hm] at le
  · have e := periodic (m - T) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [e]
    exact ih (m - T) (by omega) (by omega)

/-! ### The result -/

/-- **Section 17.3**: "`F_{2,3,5} - f_a` is not rational for any weight `a` of the form (W), so Theorem B does not apply even after a rational shift."
Here `S` is any finite set of primes, and `M`, `b`, `D` and the polynomials of the weight are arbitrary. Uses: none. Difference: none. -/
theorem not_rational (hF : IsF235 F) (hS : PrimeSet S) (a : Weight S M b D) : F - weightSeries a ∉ rational := by
  intro rat
  obtain ⟨n₀, T, hT, periodic⟩ := eventually_periodic rat (frozen hF hS a)
  obtain ⟨C₁, pos₁, h₁⟩ := bounded (c := fun n => PowerSeries.coeff n (F - weightSeries a)) hT periodic
  obtain ⟨C₂, -, h₂⟩ := small_weight a
  have key (j : ℕ) (hj : max n₀ 1 ≤ j) : 1 ≤ (C₁ + C₂) * ((j : ℝ) ^ D / 2 ^ j) := by
    have j1 : 1 ≤ j := (le_max_right _ _).trans hj
    have large : n₀ ≤ 30 ^ j := ((le_max_left _ _).trans hj).trans (Nat.lt_pow_self (by norm_num)).le
    obtain ⟨m, hm, le⟩ := large_coefficient hF j
    have split : PowerSeries.coeff (30 ^ j) F = PowerSeries.coeff (30 ^ j) (F - weightSeries a) + a.seq (30 ^ j) := by
      rw [map_sub, weightSeries, PowerSeries.coeff_mk, sub_add_cancel]
    have size : (m : ℝ) ≤ C₁ + C₂ * (j : ℝ) ^ D := by
      have e : ‖embed (PowerSeries.coeff (30 ^ j) F)‖ = m := by rw [hm, map_natCast, Complex.norm_natCast]
      rw [← e, split, map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ _ large) (h₂ j j1))
    have two : (2 : ℝ) ^ j ≤ m := by exact_mod_cast (exponential j).trans le
    have one : (1 : ℝ) ≤ (j : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast j1)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have limit := (tendsto_pow_const_div_const_pow_of_one_lt D (one_lt_two (α := ℝ))).const_mul (C₁ + C₂)
  rw [mul_zero] at limit
  have := ge_of_tendsto limit (Filter.eventually_atTop.mpr ⟨_, key⟩)
  exact absurd this (not_le.mpr one_pos)

/-- **Section 17.3**: "So `F_{2,3,5}` is not a series `f_a`." Uses: none. Difference: none. -/
theorem not_weight (hF : IsF235 F) (hS : PrimeSet S) (a : Weight S M b D) : F ≠ weightSeries a := fun e =>
  not_rational hF hS a (by rw [e, sub_self]; exact Submodule.zero_mem _)

end
end CandidateI.Text.NotAWeight
