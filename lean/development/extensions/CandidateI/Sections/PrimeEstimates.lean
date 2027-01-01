import ArticleOne.I4BaseGain
import ArticleOne.I4BaseEnergy
import Mathlib.NumberTheory.Chebyshev

/-!
# Article I, proof of Lemma 14.2 (`sp:mod`): the estimates on primes

* `chebyshev`: the chain of estimates that gives `ϑ(x) ≍ x`.
* `pairs_bound`: for each fixed `k ≥ 1`, the number of primes `q ≤ x` with `kq + 1` prime is `O_k(x/log² x)`.
The first uses the file `Mathlib.NumberTheory.Chebyshev`, the second the Selberg weights of the stable development.
No external input is used.
-/

set_option autoImplicit false
open Filter Asymptotics
open scoped Chebyshev

namespace CandidateI.Sections
noncomputable section

/-! ### Chebyshev -/

/-- `ϑ(2n) - ϑ(n) ≤ 2n log 2`, from the central binomial coefficient. -/
theorem theta_double (n : ℕ) : θ ((2 * n : ℕ) : ℝ) - θ n ≤ 2 * n * Real.log 2 := by
  have sub : n.primesLE ⊆ (2 * n).primesLE := fun p hp => by
    obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
    exact Nat.mem_primesLE.2 ⟨by omega, b⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sdiff sub, add_sub_cancel_right]
  have mem : ∀ p ∈ (2 * n).primesLE \ n.primesLE, p.Prime ∧ n < p ∧ p ≤ 2 * n := fun p hp => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨a, pr⟩ := Nat.mem_primesLE.1 a
    exact ⟨pr, not_le.1 fun h => b (Nat.mem_primesLE.2 ⟨h, pr⟩), a⟩
  have dvd : (∏ p ∈ (2 * n).primesLE \ n.primesLE, p) ∣ Nat.centralBinom n := by
    refine Finset.prod_primes_dvd _ (fun p hp => (mem p hp).1.prime) fun p hp => ?_
    obtain ⟨pr, a, b⟩ := mem p hp
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact pr.dvd_choose a (by omega) b
  have le := (Nat.le_of_dvd (Nat.centralBinom_pos n) dvd).trans (Nat.centralBinom_le_four_pow n)
  have le' : (∏ p ∈ (2 * n).primesLE \ n.primesLE, (p : ℝ)) ≤ (2 : ℝ) ^ (2 * n) := by
    have h : ((∏ p ∈ (2 * n).primesLE \ n.primesLE, p : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr le
    rw [Nat.cast_prod] at h
    refine h.trans (le_of_eq ?_)
    rw [pow_mul, Nat.cast_pow]
    norm_num
  have pos : ∀ p ∈ (2 * n).primesLE \ n.primesLE, (p : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (mem p hp).1.ne_zero
  rw [← Real.log_prod pos]
  refine (Real.log_le_log (Finset.prod_pos fun p hp => ?_) le').trans (le_of_eq ?_)
  · exact_mod_cast (mem p hp).1.pos
  · rw [Real.log_pow]
    push_cast
    ring

/-- `4^n/(2n+1) ≤ binom(2n, n) ≤ exp ψ(2n)`. -/
theorem central_bounds (n : ℕ) : (4 : ℝ) ^ n / (2 * n + 1) ≤ Nat.centralBinom n ∧
    (Nat.centralBinom n : ℝ) ≤ Real.exp (ψ ((2 * n : ℕ) : ℝ)) := by
  constructor
  · rw [div_le_iff₀ (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have a := Nat.four_pow_le_two_mul_self_mul_centralBinom n h
      have a' : (4 : ℝ) ^ n ≤ 2 * n * Nat.centralBinom n := by exact_mod_cast a
      have b : (0 : ℝ) ≤ Nat.centralBinom n := Nat.cast_nonneg _
      nlinarith
  · have pos : 0 < Nat.lcmUpto (2 * n) := Nat.lcmUpto_pos _
    rw [Chebyshev.psi_eq_log_lcmUpto, Real.exp_log (by exact_mod_cast pos)]
    refine Nat.cast_le.2 (Nat.le_of_dvd pos ?_)
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Chebyshev.choose_dvd_lcmUpto (by omega)

/-- `ψ(x) - ϑ(x) = O(√x log x)`. -/
theorem psi_sub_theta_isBigO : (fun x : ℝ => ψ x - θ x) =O[atTop] fun x => √x * Real.log x := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Real.norm_of_nonneg (sub_nonneg.2 (Chebyshev.theta_le_psi x)),
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx)), ← mul_assoc]
  exact Chebyshev.psi_sub_theta_le hx

/-- `ϑ(x) ≍ x`. -/
theorem theta_isTheta : (fun x : ℝ => θ x) =Θ[atTop] fun x => x := by
  constructor
  · refine IsBigO.of_bound (Real.log 4) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.norm_of_nonneg (Chebyshev.theta_nonneg x), Real.norm_of_nonneg hx]
    exact Chebyshev.theta_le_log4_mul_x hx
  · have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have s : (fun x : ℝ => √x * Real.log x) =o[atTop] fun x => √x * x ^ (1 / 2 : ℝ) :=
      (isBigO_refl _ _).mul_isLittleO (isLittleO_log_rpow_atTop (by norm_num))
    refine IsBigO.of_bound (2 / Real.log 2) ?_
    filter_upwards [s.bound (show 0 < Real.log 2 / 16 by positivity),
      Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 16 by positivity),
      eventually_ge_atTop 16] with x h1 h2 hx
    have x0 : 0 ≤ x := by linarith
    have lx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have rt : √x * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt x0]
    rw [rt, Real.norm_of_nonneg x0, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) lx)] at h1
    rw [id, Real.norm_of_nonneg x0, Real.norm_of_nonneg lx] at h2
    have h3 : Real.log (x + 2) ≤ 2 * Real.log x := by
      rw [← Real.log_rpow (by linarith : 0 < x)]
      refine Real.log_le_log (by linarith) ?_
      rw [Real.rpow_two]
      nlinarith
    have low := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
    rw [Real.norm_of_nonneg x0, Real.norm_of_nonneg (Chebyshev.theta_nonneg x), div_mul_eq_mul_div,
      le_div_iff₀ l2]
    nlinarith

/-- **Proof of Lemma 14.2, Chebyshev's estimate**: `ϑ(2n) - ϑ(n) ≤ 2n log 2`; `4^n/(2n+1) ≤ binom(2n,n) ≤ exp ψ(2n)`;
`ψ(x) - ϑ(x) = O(√x log x)`; `ϑ(x) ≍ x`. Uses: none. Difference: none. -/
theorem chebyshev :
    (∀ n : ℕ, θ ((2 * n : ℕ) : ℝ) - θ n ≤ 2 * n * Real.log 2) ∧
    (∀ n : ℕ, (4 : ℝ) ^ n / (2 * n + 1) ≤ Nat.centralBinom n ∧
      (Nat.centralBinom n : ℝ) ≤ Real.exp (ψ ((2 * n : ℕ) : ℝ))) ∧
    ((fun x : ℝ => ψ x - θ x) =O[atTop] fun x => √x * Real.log x) ∧
    (fun x : ℝ => θ x) =Θ[atTop] fun x => x :=
  ⟨theta_double, central_bounds, psi_sub_theta_isBigO, theta_isTheta⟩

/-! ### Prime pairs -/

open I4Base.Moduli in
/-- The bound for integers `n ≥ 2`, with `log² n` on the left. -/
theorem pairs_nat {k : ℕ} (hk : 0 < k) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ((pairs k n).card : ℝ) * Real.log n ^ 2 ≤ C * n := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 6 * k + 1 := ⟨_, rfl⟩
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have A0 : (0 : ℝ) < A := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨100 * (A : ℝ) ^ 2 + 200 * (A : ℝ) ^ 2 + 10000 * (A : ℝ) ^ 12 / Real.log 2 ^ 2, by positivity,
    fun n hn => ?_⟩
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  set l : ℝ := Real.log n with hl
  have ll : Real.log 2 ≤ l := Real.log_le_log two_pos n2
  have l0 : 0 < l := l2.trans_le ll
  set y : ℝ := (n : ℝ) ^ (1 / 10 : ℝ) with hy
  have y1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have y10 : y ^ 10 = n := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]
    norm_num
  have ly : Real.log y = l / 10 := by
    rw [hy, Real.log_rpow n0]
    ring
  have ly' : l ≤ 10 * y := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    linarith
  obtain ⟨N, N1, N2⟩ : ∃ N : ℕ, (N : ℝ) ≤ y ∧ y < N + 1 :=
    ⟨⌊y⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one y⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = (A * N) ^ 2 := ⟨_, rfl⟩
  have z1 : (z : ℝ) ≤ (A * y) ^ 2 := by
    rw [hz]
    push_cast
    gcongr
  have z0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  -- the lower bound for the sum of the weights
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (l / (10 * A)) ^ 2 := ⟨_, rfl⟩
  have g0 : 0 < g := by
    rw [hg]
    positivity
  have gG : g ≤ gain k z := by
    refine le_trans ?_ (gainLower hk (N := N) (z := z) (by rw [hz, hA]))
    have e : (6 * (k : ℝ) + 1) = A := by
      rw [hA]
      push_cast
      ring
    rw [e, hg]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ (by positivity) A0]
    have : l / 10 ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      rw [← ly]
      refine Real.log_le_log (by linarith) ?_
      push_cast
      exact N2.le
    nlinarith
  have G0 : 0 < gain k z := g0.trans_le gG
  -- the sieve
  have main : ((pairs k n).card : ℝ) ≤ z + (n + 1) / g + (z : ℝ) ^ 4 / g ^ 2 := by
    have s := sieve hk n z
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = gain k z := ⟨_, rfl⟩
    rw [← hG] at s gG G0
    have a : ((pairs k n).card : ℝ) - z ≤ ((n : ℝ) + 1) / G + (z : ℝ) ^ 4 / G ^ 2 := by
      have e : ((n : ℝ) + 1) / G + (z : ℝ) ^ 4 / G ^ 2 = (((n : ℝ) + 1) * G + (z : ℝ) ^ 4) / G ^ 2 := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      exact s
    have b : ((n : ℝ) + 1) / G ≤ (n + 1) / g := by gcongr
    have c : (z : ℝ) ^ 4 / G ^ 2 ≤ (z : ℝ) ^ 4 / g ^ 2 := by gcongr
    linarith
  -- the three terms
  have t1 : (z : ℝ) * l ^ 2 ≤ 100 * (A : ℝ) ^ 2 * n := by
    calc (z : ℝ) * l ^ 2 ≤ (A * y) ^ 2 * (10 * y) ^ 2 := by gcongr
      _ = 100 * (A : ℝ) ^ 2 * y ^ 4 := by ring
      _ ≤ 100 * (A : ℝ) ^ 2 * y ^ 10 := by gcongr; first | exact y1 | norm_num
      _ = 100 * (A : ℝ) ^ 2 * n := by rw [y10]
  have t2 : ((n : ℝ) + 1) / g * l ^ 2 ≤ 200 * (A : ℝ) ^ 2 * n := by
    have e : ((n : ℝ) + 1) / g * l ^ 2 = 100 * (A : ℝ) ^ 2 * (n + 1) := by
      rw [hg]
      field_simp
      ring
    rw [e]
    have : 0 < (A : ℝ) ^ 2 := by positivity
    nlinarith
  have t3 : (z : ℝ) ^ 4 / g ^ 2 * l ^ 2 ≤ 10000 * (A : ℝ) ^ 12 / Real.log 2 ^ 2 * n := by
    have e : (z : ℝ) ^ 4 / g ^ 2 * l ^ 2 = 10000 * (A : ℝ) ^ 4 * (z : ℝ) ^ 4 / l ^ 2 := by
      rw [hg]
      field_simp
      ring
    rw [e]
    calc 10000 * (A : ℝ) ^ 4 * (z : ℝ) ^ 4 / l ^ 2
        ≤ 10000 * (A : ℝ) ^ 4 * ((A * y) ^ 2) ^ 4 / Real.log 2 ^ 2 := by gcongr
      _ = 10000 * (A : ℝ) ^ 12 / Real.log 2 ^ 2 * y ^ 8 := by ring
      _ ≤ 10000 * (A : ℝ) ^ 12 / Real.log 2 ^ 2 * y ^ 10 := by gcongr; first | exact y1 | norm_num
      _ = 10000 * (A : ℝ) ^ 12 / Real.log 2 ^ 2 * n := by rw [y10]
  calc ((pairs k n).card : ℝ) * l ^ 2 ≤ (z + (n + 1) / g + (z : ℝ) ^ 4 / g ^ 2) * l ^ 2 := by gcongr
    _ = z * l ^ 2 + (n + 1) / g * l ^ 2 + (z : ℝ) ^ 4 / g ^ 2 * l ^ 2 := by ring
    _ ≤ 100 * (A : ℝ) ^ 2 * n + 200 * (A : ℝ) ^ 2 * n +
        10000 * (A : ℝ) ^ 12 / Real.log 2 ^ 2 * n := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- **Proof of Lemma 14.2, the Selberg upper bound**: for each fixed `k ≥ 1` the number of primes `q ≤ x` with `kq + 1`
prime is `O_k(x/log² x)`. Uses: none. Difference: the statement is for every real `x ≥ 2`; the sieving limit in the proof
is a multiple of `x^{1/5}` and not `x^{1/10}`. -/
theorem pairs_bound {k : ℕ} (hk : 0 < k) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (((Finset.Icc 1 ⌊x⌋₊).filter fun q => q.Prime ∧ (k * q + 1).Prime).card : ℝ) ≤
      C * (x / Real.log x ^ 2) := by
  obtain ⟨C, C0, h⟩ := pairs_nat hk
  refine ⟨4 * C, by positivity, fun x hx => ?_⟩
  have n2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have n2' : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast n2
  have fl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have up : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have lx : 0 < Real.log x := Real.log_pos (by linarith)
  have ll : Real.log x ≤ 2 * Real.log ⌊x⌋₊ := by
    rw [← Real.log_rpow (by linarith : (0 : ℝ) < ⌊x⌋₊)]
    refine Real.log_le_log (by linarith) ?_
    rw [Real.rpow_two]
    nlinarith
  have e : ((Finset.Icc 1 ⌊x⌋₊).filter fun q => q.Prime ∧ (k * q + 1).Prime) =
      I4Base.Moduli.pairs k ⌊x⌋₊ := by
    ext q
    simp only [I4Base.Moduli.pairs, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨-, b⟩, c, d⟩
      exact ⟨⟨b, c⟩, d⟩
    · rintro ⟨⟨b, c⟩, d⟩
      exact ⟨⟨c.one_le, b⟩, c, d⟩
  rw [e, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc ((I4Base.Moduli.pairs k ⌊x⌋₊).card : ℝ) * Real.log x ^ 2
      ≤ ((I4Base.Moduli.pairs k ⌊x⌋₊).card : ℝ) * (2 * Real.log ⌊x⌋₊) ^ 2 := by gcongr
    _ = 4 * (((I4Base.Moduli.pairs k ⌊x⌋₊).card : ℝ) * Real.log ⌊x⌋₊ ^ 2) := by ring
    _ ≤ 4 * (C * ⌊x⌋₊) := by linarith [h _ n2]
    _ ≤ 4 * C * x := by nlinarith

end
end CandidateI.Sections
