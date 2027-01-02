import CandidateI.RotDiffTwo
import CandidateI.PascalMultinomial
import CandidateI.Printed.JetValues

/-!
# The coefficients of the series `F_a` of Section 16.3, and the difference for `η = -1`

Article I, Section 16 (`applications.tex`, "Arguments moved by a local automorphism"). For a finite set `S` of primes, `F_a(0) = 0` and
`(1 - ∑_{p ∈ S} V_p)^a F_a = z/(1 - z)`; the article has `S = {2, 3, 5}`.

* `euler_equation`: the equation of `θ^k F_a`, which gives its symbol.
* `coefficient`: `[z^n] θ^k F_a = n^k W_a(ν(n))`, and these numbers are natural numbers.
* `opposite_difference`: the formula for `(θ^k F_a)(-z) - (θ^k F_a)(z)`.
* `ordinary_combination`: `z^k F^{(k)}` is a combination of the `θ^i F`, `i ≤ k`, with the coefficients of the falling factorial.

No external input is used.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base Finset MvPolynomial
open scoped Classical

namespace CandidateI.Text.RotatedCoefficients
noncomputable section

variable {S : Alphabet}

/-- The polynomial `1 - ∑_{p ∈ S} X_p`. -/
def operator (S : Alphabet) : MvPolynomial S K := 1 - ∑ p : S, C (1 : K) * X p

/-- `F` is the series `F_a` of the alphabet `S`. -/
def IsF (S : Alphabet) (a : ℕ) (F : Series) : Prop :=
  PowerSeries.constantCoeff F = 0 ∧ applyOp S (operator S ^ a) F = CandidateI.RotDiffTwo.geom

/-- `ν(n) = (ν_p(n))_{p ∈ S}`. -/
def exponents (S : Alphabet) (n : ℕ) : S →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p : S => n.factorization p

/-- `W_a(x) = ∑_{0 ≤ y ≤ x} (a)_{|y|} / ∏_p y_p!`, with `|y| = ∑_p y_p` and `(a)_m = a (a + 1) ⋯ (a + m - 1)`. -/
def W (a : ℕ) (x : S →₀ ℕ) : K :=
  ∑ y ∈ Icc 0 x, (a.ascFactorial (∑ p : S, y p) : K) / ∏ p : S, ((y p).factorial : K)

/-! ### The power series `(1 - ∑ X_p)^{-a}` -/

/-- The series with the coefficients `C(a + |y| - 1, |y|) |y|! / ∏_p y_p!`. -/
def inversePower (S : Alphabet) (a : ℕ) : RowRing S :=
  fun y => (((a + ∑ p : S, y p - 1).choose (∑ p : S, y p) * Nat.multinomial univ y : ℕ) : K)

theorem coeff_inversePower (a : ℕ) (y : S →₀ ℕ) : MvPowerSeries.coeff y (inversePower S a) =
    (((a + ∑ p : S, y p - 1).choose (∑ p : S, y p) * Nat.multinomial univ y : ℕ) : K) := rfl

theorem coeff_inversePower_printed (a : ℕ) (y : S →₀ ℕ) : MvPowerSeries.coeff y (inversePower S a) =
    (a.ascFactorial (∑ p : S, y p) : K) / ∏ p : S, ((y p).factorial : K) := by
  have nz : (∏ p : S, ((y p).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff nz, coeff_inversePower, ← Nat.cast_prod, ← Nat.cast_mul, Nat.ascFactorial_eq_factorial_mul_choose',
    ← Nat.multinomial_spec univ y]
  exact congrArg Nat.cast (by ring)

theorem coe_operator : (operator S : RowRing S) = 1 - ∑ p : S, MvPowerSeries.X p := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (1 - ∑ p : S, C (1 : K) * X p) = _
  rw [map_sub, map_one, map_sum]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [MvPolynomial.C_1, one_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

theorem operator_mul (a : ℕ) : (operator S : RowRing S) * inversePower S (a + 1) = inversePower S a := by
  refine MvPowerSeries.ext fun e => ?_
  rw [coe_operator, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
  simp only [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul, coeff_inversePower]
  by_cases he : e = 0
  · subst he
    simp [Nat.multinomial]
  obtain ⟨M, hM⟩ : ∃ M, ∑ p : S, e p = M + 1 := by
    obtain ⟨q, hq⟩ := Finsupp.ne_iff.mp he
    have le : e q ≤ ∑ p : S, e p := Finset.single_le_sum (fun q _ => Nat.zero_le (e q)) (mem_univ q)
    have ne : e q ≠ 0 := hq
    exact ⟨∑ p : S, e p - 1, by omega⟩
  have pascal : (((a + 1 + ∑ p : S, e p - 1).choose (∑ p : S, e p) * Nat.multinomial univ e : ℕ) : K) =
      (((a + ∑ p : S, e p - 1).choose (∑ p : S, e p) * Nat.multinomial univ e : ℕ) : K) +
        (((a + M).choose M * Nat.multinomial univ e : ℕ) : K) := by
    rw [hM, show a + 1 + (M + 1) - 1 = a + M + 1 by omega, show a + (M + 1) - 1 = a + M by omega, Nat.choose_succ_succ',
      add_mul, Nat.cast_add]
    exact add_comm _ _
  rw [sub_eq_iff_eq_add]
  refine pascal.trans ?_
  congr 1
  rw [CandidateI.PascalMultinomial.multinomial_rec e he, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : Finsupp.single p 1 ≤ e
  · have total : ∑ q : S, (e - Finsupp.single p 1 : S →₀ ℕ) q = M := by
      have split : ∑ q : S, e q =
          ∑ q : S, (e - Finsupp.single p 1 : S →₀ ℕ) q + ∑ q : S, (Finsupp.single p 1 : S →₀ ℕ) q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finsupp.add_apply, tsub_add_cancel_of_le h]
      have one : ∑ q : S, (Finsupp.single p 1 : S →₀ ℕ) q = 1 := by simp [Finsupp.single_apply]
      rw [hM, one] at split
      exact (Nat.add_right_cancel split).symm
    rw [ite_eq_left h, ite_eq_left h, total, show a + 1 + M - 1 = a + M by omega]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, Nat.cast_zero]

theorem pow_operator_mul (a : ℕ) : ((operator S ^ a : MvPolynomial S K) : RowRing S) * inversePower S a = 1 := by
  induction a with
  | zero =>
    rw [pow_zero, MvPolynomial.coe_one, one_mul]
    refine MvPowerSeries.ext fun e => ?_
    rw [coeff_inversePower, MvPowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he
      simp [Nat.multinomial]
    · obtain ⟨q, hq⟩ := Finsupp.ne_iff.mp he
      have le : e q ≤ ∑ p : S, e p := Finset.single_le_sum (fun q _ => Nat.zero_le (e q)) (mem_univ q)
      have ne : e q ≠ 0 := hq
      have none : (0 + ∑ p : S, e p - 1).choose (∑ p : S, e p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [ite_eq_right he, none, zero_mul, Nat.cast_zero]
  | succ a ih => rw [pow_succ, MvPolynomial.coe_mul, mul_assoc, operator_mul, ih]

/-! ### The coefficients of `F_a` -/

theorem exponents_index (hS : PrimeSet S) (e : S →₀ ℕ) {y : ℕ} (hy : PrimitiveIndex S y) :
    exponents S (index S e * y) = e := by
  ext p
  change (index S e * y).factorization p = e p
  rw [Nat.factorization_mul (indexPos hS e).ne' hy.1.ne', Finsupp.add_apply, indexFactor hS,
    Nat.factorization_eq_zero_of_not_dvd (hy.2 p), add_zero]

/-- The coefficient of `z^n` in `F_a` is a sum of natural numbers. -/
theorem coefficient_sum (hS : PrimeSet S) {a : ℕ} {F : Series} (hF : IsF S a F) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n F = ∑ y ∈ Icc 0 (exponents S n), MvPowerSeries.coeff y (inversePower S a) := by
  obtain ⟨e, y, hy, rfl⟩ := factorIndex hS hn
  have row : profile S y F = inversePower S a * profile S y CandidateI.RotDiffTwo.geom := by
    rw [← hF.2, rowAction hS hy, ← mul_assoc, mul_comm (inversePower S a), pow_operator_mul, one_mul]
  rw [exponents_index hS e hy, ← profileCoeff, row, MvPowerSeries.coeff_mul]
  refine Finset.sum_nbij' Prod.fst (fun y => (y, e - y)) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun _ _ => rfl)
    fun x _ => ?_
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have le : x.1 ≤ x.1 + x.2 := le_self_add
    rw [hx] at le
    exact Finset.mem_Icc.mpr ⟨Finsupp.le_def.mpr fun _ => Nat.zero_le _, le⟩
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le (Finset.mem_Icc.mp hy).2)
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine Prod.ext rfl ?_
    change e - x.1 = x.2
    rw [← hx, add_tsub_cancel_left]
  · rw [profileCoeff, CandidateI.RotDiffTwo.geom, PowerSeries.coeff_mk,
      ite_eq_right (Nat.mul_pos (indexPos hS x.2) hy.1).ne', mul_one]

/-- **Section 16.3**: "The symbol of `θ^k F_a` is `(1 - 2^k X_2 - 3^k X_3 - 5^k X_5)^{-a}` on `Θ_{k,1}`", as an equation:
`(1 - ∑_p p^k V_p)^a θ^k F_a = θ^k (z/(1 - z)) = ∑_{n ≥ 1} n^k z^n`.
Uses: none. Difference: every finite set of primes `S`; the equation determines the symbol. -/
theorem euler_equation (hS : PrimeSet S) {a : ℕ} {F : Series} (hF : IsF S a F) (k : ℕ) :
    applyOp S ((1 - ∑ p : S, C (((p : ℕ) : K) ^ k) * X p) ^ a) (euler k F) = euler k CandidateI.RotDiffTwo.geom := by
  have h := CandidateI.RotDiff.euler_applyOp hS k (operator S ^ a) hF.1
  rw [operator, CandidateI.RotDiff.eulerPolynomial_den k a fun _ => 1] at h
  simp only [mul_one] at h
  rw [← h, ← hF.2, operator]

/-- **Section 16.3**: "`[z^n] θ^k F_a = n^k W_a(ν(n))`, `W_a(x) = ∑_{0 ≤ y ≤ x} (a)_{y_2+y_3+y_5}/(y_2! y_3! y_5!)`, where `y ≤ x` is meant
coordinatewise and `(a)_m = a(a+1)⋯(a+m-1)`. These coefficients are integers."
Uses: none. Difference: every finite set of primes `S` in place of `{2, 3, 5}`, and `a = 0` is allowed; the coefficients are natural numbers. -/
theorem coefficient (hS : PrimeSet S) {a : ℕ} {F : Series} (hF : IsF S a F) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (euler k F) = (n : K) ^ k * W a (exponents S n) ∧
      ∃ m : ℕ, PowerSeries.coeff n (euler k F) = m := by
  have read : PowerSeries.coeff n (euler k F) = (n : K) ^ k * PowerSeries.coeff n F := by rw [coeffEuler, eulerLet]
  refine ⟨?_, n ^ k * ∑ y ∈ Icc 0 (exponents S n),
    (a + ∑ p : S, y p - 1).choose (∑ p : S, y p) * Nat.multinomial univ y, ?_⟩
  · rw [read, coefficient_sum hS hF hn, W]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => coeff_inversePower_printed a y)
  · rw [read, coefficient_sum hS hF hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => coeff_inversePower a y)

/-! ### The difference for `η = -1` -/

/-- `f(-z) - f(z)`. -/
def opposite (f : Series) : Series := PowerSeries.rescale (-1 : K) f - f

theorem opposite_sub (f g : Series) : opposite (f - g) = opposite f - opposite g := by
  rw [opposite, opposite, opposite, map_sub]
  abel

theorem opposite_sum {ι : Type} (t : Finset ι) (f : ι → Series) : opposite (∑ i ∈ t, f i) = ∑ i ∈ t, opposite (f i) := by
  simp only [opposite, map_sum, Finset.sum_sub_distrib]

theorem opposite_even {d : ℕ} (hd : Even d) (f : Series) : opposite (V d f) = 0 := by
  rw [opposite, CandidateI.RotDiff.rescale_V, hd.neg_one_pow, PowerSeries.rescale_one, RingHom.id_apply, sub_self]

theorem V_sub (d : ℕ) (f g : Series) : V d (f - g) = V d f - V d g := by
  refine PowerSeries.ext fun n => ?_
  by_cases h : d ∣ n <;> simp [V, h]

theorem opposite_odd {d : ℕ} (hd : Odd d) (f : Series) : opposite (V d f) = V d (opposite f) := by
  change PowerSeries.rescale (-1 : K) (V d f) - V d f = V d (PowerSeries.rescale (-1 : K) f - f)
  rw [CandidateI.RotDiff.rescale_V, hd.neg_one_pow, V_sub]

/-- One factor `1 - ∑ V_p`. -/
theorem apply_operator (G : Series) : applyOp S (operator S) G = G - ∑ p ∈ S, V p G := by
  rw [operator, opSub, opOne, CandidateI.RotDiffTwo.applyOp_sum, ← Finset.sum_coe_sort S fun p => V p G]
  refine congrArg (G - ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [MvPolynomial.C_1, one_mul, opVar]

theorem erase_prime (hS : PrimeSet S) : PrimeSet (S.erase 2) := fun p hp => hS p (Finset.mem_of_mem_erase hp)

theorem opposite_operator (hS : PrimeSet S) (two : 2 ∈ S) (G : Series) :
    opposite (applyOp S (operator S) G) = applyOp (S.erase 2) (operator (S.erase 2)) (opposite G) := by
  rw [apply_operator, apply_operator, opposite_sub, opposite_sum, ← Finset.add_sum_erase S _ two, opposite_even even_two, zero_add]
  refine congrArg (opposite G - ·) (Finset.sum_congr rfl fun p hp => ?_)
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hp
  exact opposite_odd ((hS p mem).odd_of_ne_two ne) G

theorem constantCoeff_opposite (f : Series) : PowerSeries.constantCoeff (opposite f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, opposite, map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul, sub_self]

theorem opposite_pow (hS : PrimeSet S) (two : 2 ∈ S) (a : ℕ) {G : Series} (zero : PowerSeries.constantCoeff G = 0) :
    opposite (applyOp S (operator S ^ a) G) = applyOp (S.erase 2) (operator (S.erase 2) ^ a) (opposite G) := by
  induction a with
  | zero => rw [pow_zero, pow_zero, opOne, opOne]
  | succ a ih =>
    rw [pow_succ', pow_succ', opMul hS _ _ zero, opMul (erase_prime hS) _ _ (constantCoeff_opposite G), opposite_operator hS two, ih]

theorem opposite_geom : opposite CandidateI.RotDiffTwo.geom =
    (-2 : K) • (CandidateI.RotDiffTwo.geom - V 2 CandidateI.RotDiffTwo.geom) := by
  refine PowerSeries.ext fun n => ?_
  rw [opposite, map_sub, PowerSeries.coeff_rescale, map_smul, map_sub, V, PowerSeries.coeff_mk, CandidateI.RotDiffTwo.geom,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_eq_mul]
  rcases Nat.even_or_odd n with even | odd
  · rw [even.neg_one_pow, ite_eq_left (even_iff_two_dvd.mp even)]
    by_cases h : n = 0
    · rw [h]
      simp
    · have half : n / 2 ≠ 0 := by
        obtain ⟨m, hm⟩ := even
        omega
      rw [ite_eq_right h, ite_eq_right half]
      ring
  · have ndvd : ¬ 2 ∣ n := fun d => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)
    have n0 : n ≠ 0 := by
      rintro rfl
      exact ndvd (dvd_zero 2)
    rw [odd.neg_one_pow, ite_eq_right ndvd, ite_eq_right n0]
    ring

/-- The operator `1 - ∑ V_p` to the power `a` is injective on the series without constant term. -/
theorem operator_injective (hS : PrimeSet S) (a : ℕ) {f g : Series} (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0) (h : applyOp S (operator S ^ a) f = applyOp S (operator S ^ a) g) : f = g := by
  have inv : inversePower S a * ((operator S ^ a : MvPolynomial S K) : RowRing S) = 1 := by
    rw [mul_comm]
    exact pow_operator_mul a
  exact (operateRow_from_inverse hS _ _ inv hf h).symm.trans (operateRow_from_inverse hS _ _ inv hg rfl)

theorem applyOp_smul (hS : PrimeSet S) (P : MvPolynomial S K) (c : K) (f : Series) : applyOp S P (c • f) = c • applyOp S P f := by
  obtain ⟨L, hL⟩ := opLinear hS P
  rw [← hL, ← hL, map_smul]

/-- `F_a(-z) - F_a(z) = -2 (H_a - V_2 H_a)`. -/
theorem opposite_F (hS : PrimeSet S) (two : 2 ∈ S) {a : ℕ} {F H : Series} (hF : IsF S a F) (hH : IsF (S.erase 2) a H) :
    opposite F = (-2 : K) • (H - V 2 H) := by
  have hT := erase_prime hS
  have zeroV : PowerSeries.constantCoeff (V 2 H) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, V, PowerSeries.coeff_mk, ite_eq_left (dvd_zero 2), Nat.zero_div,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hH.1]
  have zero : PowerSeries.constantCoeff ((-2 : K) • (H - V 2 H)) = 0 := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_sub, hH.1, zeroV, sub_zero, mul_zero]
  -- `V_2` commutes with the operator of `S \ {2}`
  have commute : applyOp (S.erase 2) (operator (S.erase 2) ^ a) (V 2 H) = V 2 CandidateI.RotDiffTwo.geom := by
    have wide := Finset.erase_subset 2 S
    rw [← widenAction hT hS wide _ zeroV, show V 2 H = applyOp S (X ⟨2, two⟩) H from (opVar ⟨2, two⟩ H).symm,
      ← opMul hS _ _ hH.1, mul_comm, opMul hS _ _ hH.1, widenAction hT hS wide _ hH.1, hH.2]
    exact opVar ⟨2, two⟩ _
  refine operator_injective hT a (constantCoeff_opposite F) zero ?_
  rw [← opposite_pow hS two a hF.1, hF.2, opposite_geom, applyOp_smul hT, CandidateI.RotDiff.applyOp_sub hT, hH.2, commute]

/-- **Section 16.3**: "For `η = -1` the difference is explicit. [...]
`(θ^k F_a)(-z) - (θ^k F_a)(z) = -2((θ^k H_a)(z) - 2^k (θ^k H_a)(z^2)) = -2 θ^k(H_a - V_2 H_a)`, where `H_a(0) = 0` and
`(1 - V_3 - V_5)^a H_a = z/(1 - z)`."
Uses: none. Difference: every finite set of primes `S` that contains `2`; then `H_a` belongs to `S \ {2}`. -/
theorem opposite_difference (hS : PrimeSet S) (two : 2 ∈ S) {a : ℕ} {F H : Series} (hF : IsF S a F) (hH : IsF (S.erase 2) a H) (k : ℕ) :
    PowerSeries.rescale (-1 : K) (euler k F) - euler k F = (-2 : K) • (euler k H - (2 : K) ^ k • V 2 (euler k H)) ∧
      PowerSeries.rescale (-1 : K) (euler k F) - euler k F = (-2 : K) • euler k (H - V 2 H) := by
  have second : PowerSeries.rescale (-1 : K) (euler k F) - euler k F = (-2 : K) • euler k (H - V 2 H) := by
    rw [← CandidateI.RotDiff.euler_smul, ← opposite_F hS two hF hH]
    refine PowerSeries.ext fun n => ?_
    rw [opposite, map_sub, PowerSeries.coeff_rescale, coeffEuler, coeffEuler, map_sub, PowerSeries.coeff_rescale]
    ring
  have inside : euler k (H - V 2 H) = euler k H - (2 : K) ^ k • V 2 (euler k H) := by
    have e := eulerDilate k 2 H
    rw [Nat.cast_ofNat] at e
    rw [← e]
    refine PowerSeries.ext fun n => ?_
    rw [map_sub, coeffEuler, coeffEuler, coeffEuler, map_sub, mul_sub]
  exact ⟨by rw [second, inside], second⟩

/-! ### Ordinary derivatives -/

/-- **Section 16.3**, before Corollary 16.8: "`f = z^k F_a^{(k)}`, a combination of the `θ^i F_a` with `i ≤ k` and Stirling coefficients":
`z^k F^{(k)} = ∑_{i ≤ k} s(k, i) θ^i F`, where `s(k, i) ∈ ℤ` is the coefficient of `X^i` in `X (X - 1) ⋯ (X - k + 1)`, and `s(k, k) = 1`.
Uses: none. Difference: every power series `F`. -/
theorem ordinary_combination (F : Series) (k : ℕ) :
    (PowerSeries.X : Series) ^ k * CandidateI.Printed.FirstPowers.ordinary k F =
        ∑ i ∈ range (k + 1), (((descPochhammer ℤ k).coeff i : ℤ) : K) • euler i F ∧
      (descPochhammer ℤ k).coeff k = 1 := by
  constructor
  · rw [CandidateI.Printed.FirstPowers.ordinary_euler]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CandidateI.Printed.FirstPowers.stirling, ← descPochhammer_map (Int.castRingHom K) k, Polynomial.coeff_map, eq_intCast]
  · have h := (monic_descPochhammer ℤ k).coeff_natDegree
    rwa [descPochhammer_natDegree] at h

end
end CandidateI.Text.RotatedCoefficients
