import CandidateII.Zeros.Examples
import CandidateII.Zeros.Criterion
import CandidateII.Zeros.OpeningEquation

/-!
# The test on zeros is not a pointwise criterion

`q = 2`, `ℓ = 3`, `A = (1-z)(1-3z)`, `B = 1 - 27z`. The pair `β = 1/3`, `k = 1` satisfies `A(β) = B(β³) = 0`, so the test of
page 2 fails and there is a dependence at `β`. At `α` with `α² = 1/3 = β` the family is independent, although `α` has the
power `β`.

* `relation_at_third`: `(208/243) F(1/3) + 8 F(1/27) = 104/243 + 4/13`, from the equation at `1/3` and at `1/27`.
* `dependent_at_third_values`: the values `F((1/3)^n)`, `n` odd, are dependent. No external input is used.
* `regression_fullRowRank`: at `α` all the matrices `T_h(α)` have full row rank. The only place where a row can be lost is the
  step at `α² = 1/3`, whose left kernel is the line of `(208/243) e_1 + 8 e_3`; the only candidate row at level zero is `e_1`,
  and its image `A(α) e_1 + B(α) e_3` is not on this line since `-8 A(α) + (208/243) B(α) ≠ 0`.
* `exact_number`: for `α = 1/√3` this number is `(720 √3 - 3680)/243`.
* `regression`: the dependence at `1/3`, and the independence at `α`: the family `(θ^j F)(α^n)`, `j ≥ 0`, `n` odd, is independent at `α`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II177 II195 II222 II228 Finset
open CandidateII.Bridge (Qbar)

/-! ### The dependence at `1/3` -/

/-- The explicit relation between the rows `1` and `3` at `β = 1/3`:
`(208/243) F(1/3) + 8 F(1/27) = 104/243 + 4/13`. -/
theorem relation_at_third {F : ℂ → ℂ} (hF : IsSolution 2 3 exA (exB 3) F) :
    208 / 243 * F (1 / 3) + 8 * F ((1 / 3) ^ 3) = 104 / 243 + 4 / 13 := by
  have h1 := hF.equation (1 / 3) (by norm_num)
  have h2 := hF.equation ((1 / 3) ^ 3) (by norm_num)
  rw [aeval_exA, aeval_exB] at h1 h2
  rw [h1, h2]
  norm_num
  ring

/-- **Both values are transcendental** (end of Section 6, on Example 1.3): `F(1/3)` and `F(1/27)` are affine functions of
the same transcendental number `F((1/3)^6)`. So a dependent list need not contain an algebraic number.

Uses: OpenAI library (through Theorem A.1). -/
theorem both_transcendental {F : ℂ → ℂ} (hF : IsSolution 2 3 exA (exB 3) F) :
    F (1 / 3) = 1 / 2 - 8 * F ((1 / 3) ^ 6) ∧ F ((1 / 3) ^ 3) = 1 / 26 + 208 / 243 * F ((1 / 3) ^ 6) ∧
      Transcendental Qbar (F (1 / 3)) ∧ Transcendental Qbar (F ((1 / 3) ^ 3)) := by
  have h1 := hF.equation (1 / 3) (by norm_num)
  have h2 := hF.equation ((1 / 3) ^ 3) (by norm_num)
  rw [aeval_exA, aeval_exB] at h1 h2
  have e1 : F (1 / 3) = 1 / 2 - 8 * F ((1 / 3) ^ 6) := by
    rw [h1]
    norm_num
    ring
  have e2 : F ((1 / 3) ^ 3) = 1 / 26 + 208 / 243 * F ((1 / 3) ^ 6) := by
    rw [h2]
    norm_num
  obtain ⟨j⟩ := Mixed.exists_embedding (K := Qbar) 3
  obtain ⟨f, hf⟩ := exists_scalar (K := Qbar) (q := 2) (le_refl 2) exA_good (exB_good 3)
  have hf' : scalar 2 3 1 (by decide) ((1 - Polynomial.X) * (1 - 3 * Polynomial.X)) (1 - 27 * Polynomial.X) f := by
    convert hf using 1
    · simp [liftP, exA]
    · simp [liftP, exB]
      norm_num
  have tr := II178.endpoint204 (C := AlgebraicClosure (ZMod 3)) j f hf'
  have hv : II177.value ((1 : Qbar) / 3) f 6 0 = F ((1 / 3) ^ 6) := by
    rw [Bridge.value_eq_fn, Function.iterate_zero, id_eq, map_pow, map_div₀, map_one, map_ofNat]
    exact (solution_eq_fn (le_refl 2) exA_good (exB_good 3) hF hf (by
      rw [Metric.mem_ball, dist_zero_right]
      norm_num)).symm
  rw [hv] at tr
  refine ⟨e1, e2, fun alg => tr ?_, fun alg => tr ?_⟩
  · have h : F ((1 / 3) ^ 6) = (algebraMap Qbar ℂ (1 / 2) - F (1 / 3)) * algebraMap Qbar ℂ (1 / 8) := by
      rw [e1, map_div₀, map_div₀, map_one, map_ofNat, map_ofNat]
      ring
    rw [h]
    exact ((isAlgebraic_algebraMap _).sub alg).mul (isAlgebraic_algebraMap _)
  · have h : F ((1 / 3) ^ 6) = (F ((1 / 3) ^ 3) - algebraMap Qbar ℂ (1 / 26)) * algebraMap Qbar ℂ (243 / 208) := by
      rw [e2, map_div₀, map_div₀, map_one, map_ofNat, map_ofNat, map_ofNat]
      ring
    rw [h]
    exact (alg.sub (isAlgebraic_algebraMap _)).mul (isAlgebraic_algebraMap _)

/-- The values `F((1/3)^n)`, `n` odd, are algebraically dependent. -/
theorem dependent_at_third_values {F : ℂ → ℂ} (hF : IsSolution 2 3 exA (exB 3) F) :
    ¬ AlgebraicIndependent Qbar
      (fun n : {n : ℕ // 0 < n ∧ Nat.Coprime n 2} => F ((1 / 3 : ℂ) ^ n.val)) := by
  classical
  let n1 : {n : ℕ // 0 < n ∧ Nat.Coprime n 2} := ⟨1, by norm_num⟩
  let n3 : {n : ℕ // 0 < n ∧ Nat.Coprime n 2} := ⟨3, by norm_num⟩
  have ne : n1 ≠ n3 := by simp [n1, n3]
  refine not_independent_of_relation {n1, n3} (fun n => if n = n1 then 208 / 243 else 8) (104 / 243 + 4 / 13)
    ?_ (Finset.mem_insert_self _ _) (by simp)
  rw [Finset.sum_pair ne, ite_eq_left rfl, ite_eq_right ne.symm]
  have h := relation_at_third hF
  have c1 : algebraMap Qbar ℂ (208 / 243) = 208 / 243 := by rw [map_div₀, map_ofNat, map_ofNat]
  have c2 : algebraMap Qbar ℂ 8 = 8 := map_ofNat _ 8
  have c3 : algebraMap Qbar ℂ (104 / 243 + 4 / 13) = 104 / 243 + 4 / 13 := by
    rw [map_add, map_div₀, map_div₀, map_ofNat, map_ofNat, map_ofNat, map_ofNat]
  rw [c1, c2, c3]
  simpa only [n1, n3, pow_one] using h

/-! ### Full row rank at a square root of `1/3` -/

section Rank
variable {K : Type} [Field K] {M : ℕ} (a : Alphabet K 2 1 M)

theorem step_mul_three (hS : a.S = {1, 3}) (x : K) (h : ℕ) (v : ℕ →₀ K) (k : ℕ) :
    stepMap a x h v (3 * k) = v (3 * k) * (a.A 1).eval (x ^ (2 ^ h * (3 * k))) +
      v k * (a.A 3).eval (x ^ (2 ^ h * k)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, Finsupp.add_apply]; ring
  | single n c =>
    rw [stepMap_single, hS, Finset.sum_pair (by norm_num), Finsupp.add_apply]
    simp only [Finsupp.single_apply, mul_one, (show n * 3 = 3 * k ↔ n = k by omega)]
    congr 1 <;> split_ifs with e
    · rw [e]
    · rw [zero_mul]
    · rw [e]
    · rw [zero_mul]

theorem step_off_three (hS : a.S = {1, 3}) (x : K) (h : ℕ) (v : ℕ →₀ K) {k : ℕ} (hk : ¬ 3 ∣ k) :
    stepMap a x h v k = v k * (a.A 1).eval (x ^ (2 ^ h * k)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply]; ring
  | single n c =>
    rw [stepMap_single, hS, Finset.sum_pair (by norm_num), Finsupp.add_apply]
    simp only [Finsupp.single_apply, mul_one, (show ¬ n * 3 = k by rintro rfl; exact hk ⟨n, by ring⟩), ite_false,
      add_zero]
    split_ifs with e
    · rw [e]
    · rw [zero_mul]

/-- If the short weight does not vanish at the level `h`, the step is injective on rows with labels prime to `q`. -/
theorem step_injective (hS : a.S = {1, 3}) (x : K) (h : ℕ)
    (pivot : ∀ n : ℕ, 0 < n → n.Coprime 2 → (a.A 1).eval (x ^ (2 ^ h * n)) ≠ 0) {v : ℕ →₀ K}
    (hv : ValidRow 2 v) (z : stepMap a x h v = 0) : v = 0 := by
  by_contra ne
  obtain ⟨n, hn, least⟩ := exists_min_image v.support id (Finsupp.support_nonempty_iff.mpr ne)
  have hp := pivot n (hv n hn).1 (hv n hn).2
  have hvn := Finsupp.mem_support_iff.mp hn
  have h0 := DFunLike.congr_fun z n
  rw [Finsupp.zero_apply] at h0
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    have pk : 0 < k := Nat.pos_of_mul_pos_left (hv _ hn).1
    have hk : v k = 0 := by
      by_contra hne
      have h1 : 3 * k ≤ k := least k (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [step_mul_three a hS, hk, zero_mul, add_zero] at h0
    exact mul_ne_zero hvn hp h0
  · rw [step_off_three a hS x h v h3] at h0
    exact mul_ne_zero hvn hp h0

end Rank

section Root
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {α : K}

omit [CharZero K] in
theorem root_disk (hα : 3 * α ^ 2 = 1) : disk α := by
  have h : ‖algebraMap K ℂ α‖ ^ 2 = 1 / 3 := by
    have h1 := congrArg (fun y => ‖algebraMap K ℂ y‖) hα
    simp only [map_mul, map_pow, map_ofNat, map_one, norm_mul, norm_pow, norm_one, Complex.norm_ofNat] at h1
    linarith
  have h0 := norm_nonneg (algebraMap K ℂ α)
  constructor
  · rcases h0.eq_or_lt with e | e
    · rw [← e] at h
      norm_num at h
    · exact e
  · by_contra! hle
    have := one_le_pow₀ (n := 2) hle
    rw [h] at this
    norm_num at this

omit [CharZero K] in
/-- The powers of `α` are distinct. -/
theorem root_pow_injective (hα : 3 * α ^ 2 = 1) {i j : ℕ} (h : α ^ i = α ^ j) : i = j := by
  obtain ⟨h0, h1⟩ := root_disk hα
  apply pow_right_injective₀ h0 h1.ne
  simpa only [map_pow, norm_pow] using congrArg (fun y => ‖algebraMap K ℂ y‖) h

theorem root_short (hα : 3 * α ^ 2 = 1) {e : ℕ} (pe : 0 < e)
    (h : ((1 - Polynomial.X) * (1 - 3 * Polynomial.X) : Polynomial K).eval (α ^ e) = 0) : e = 2 := by
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_ofNat] at h
  rcases mul_eq_zero.mp h with h | h
  · have h1 : α ^ e = α ^ 0 := by rw [pow_zero]; exact (sub_eq_zero.mp h).symm
    exact absurd (root_pow_injective hα h1) pe.ne'
  · apply root_pow_injective hα
    have h3 : (3 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h3 ((sub_eq_zero.mp h).symm.trans hα.symm)

theorem root_long (hα : 3 * α ^ 2 = 1) {e : ℕ}
    (h : (1 - 27 * Polynomial.X : Polynomial K).eval (α ^ e) = 0) : e = 6 := by
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_ofNat] at h
  apply root_pow_injective hα
  have h3 : (27 : K) ≠ 0 := by norm_num
  have h6 : (27 : K) * α ^ 6 = 1 := by linear_combination (9 * α ^ 4 + 3 * α ^ 2 + 1) * hα
  exact mul_left_cancel₀ h3 ((sub_eq_zero.mp h).symm.trans h6.symm)

omit [Algebra K ℂ] in
/-- The number that decides the case: `-8 A(α) + (208/243) B(α) = (80/9) α - 3680/243`, which is not zero. -/
theorem root_number (hα : 3 * α ^ 2 = 1) :
    -8 * ((1 - α) * (1 - 3 * α)) + 208 / 243 * (1 - 27 * α) = 80 / 9 * α - 3680 / 243 ∧
      (80 / 9 * α - 3680 / 243 : K) ≠ 0 := by
  constructor
  · linear_combination (-8 : K) * hα
  · intro h
    have e : α = 46 / 27 := by linear_combination (9 / 80 : K) * h
    rw [e] at hα
    norm_num at hα

/-- For `α = 1/√3` the number is `(720 √3 - 3680)/243`. -/
theorem exact_number :
    -8 * ((1 - 1 / √3) * (1 - 3 * (1 / √3))) + 208 / 243 * (1 - 27 * (1 / √3)) = (720 * √3 - 3680) / 243 ∧
      (720 * √3 - 3680) / 243 ≠ 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : √3 ≠ 0 := by positivity
  have e : 1 / √3 = √3 / 3 := by
    rw [div_eq_div_iff hp (by norm_num), one_mul, ← sq, h3]
  constructor
  · rw [e]
    linear_combination (-8 / 3 : ℝ) * h3
  · intro h
    have h4 : √3 = 46 / 9 := by linarith
    rw [h4] at h3
    norm_num at h3

variable {M : ℕ} (a : Alphabet K 2 1 M)

/-- **Full row rank at `α`**, `α² = 1/3`, at every depth. -/
theorem regression_fullRowRank (hS : a.S = {1, 3})
    (h1 : a.A 1 = (1 - Polynomial.X) * (1 - 3 * Polynomial.X)) (h3 : a.A 3 = 1 - 27 * Polynomial.X)
    (hα : 3 * α ^ 2 = 1) (h : ℕ) : FullRowRank a α h := by
  have short (i n : ℕ) (hn : 0 < n) (z : (a.A 1).eval (α ^ (2 ^ i * n)) = 0) : 2 ^ i * n = 2 := by
    rw [h1] at z
    exact root_short hα (Nat.mul_pos (pow_pos two_pos i) hn) z
  have pivot (i : ℕ) (hi : i ≠ 1) (n : ℕ) (hn : 0 < n) (hc : n.Coprime 2) :
      (a.A 1).eval (α ^ (2 ^ i * n)) ≠ 0 := by
    intro z
    have e := short i n hn z
    rcases Nat.lt_or_ge i 1 with h0 | h0
    · obtain rfl : i = 0 := by omega
      rw [pow_zero, one_mul] at e
      subst e
      norm_num at hc
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      have h4 : 2 ^ (k + 2) * n = 4 * (2 ^ k * n) := by ring
      omega
  -- the first two steps
  have two : FullRowRank a α 2 := by
    intro u hu z
    change transportMap a α (0 + 1 + 1) u = 0 at z
    rw [transportMap_succ, transportMap_succ, transportMap_zero, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at z
    set v := stepMap a α 0 u with hvdef
    have hv : ValidRow 2 v := validRow_step a α 0 hu
    have at1 (n : ℕ) (hn : 0 < n) (z : (a.A 1).eval (α ^ (2 ^ (0 + 1) * n)) = 0) : n = 1 := by
      have := short _ n hn z
      omega
    -- the kernel of the step at `1/3` is supported on the labels `1` and `3`
    have supp (n : ℕ) : n ≠ 1 → n ≠ 3 → v n = 0 := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro n1 n3
        by_contra hvn
        have pn := (hv n (Finsupp.mem_support_iff.mpr hvn)).1
        have hA : (a.A 1).eval (α ^ (2 ^ (0 + 1) * n)) ≠ 0 := fun z => n1 (at1 n pn z)
        have hz := DFunLike.congr_fun z n
        rw [Finsupp.zero_apply] at hz
        by_cases hd : 3 ∣ n
        · obtain ⟨k, rfl⟩ := hd
          rw [step_mul_three a hS] at hz
          have second : v k * (a.A 3).eval (α ^ (2 ^ (0 + 1) * k)) = 0 := by
            by_cases k3 : k = 3
            · subst k3
              have h6 : (27 : K) * α ^ 6 = 1 := by linear_combination (9 * α ^ 4 + 3 * α ^ 2 + 1) * hα
              rw [h3]
              simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
                Polynomial.eval_ofNat]
              norm_num
              exact Or.inr (by rw [h6, sub_self])
            · rw [ih k (by omega) (by rintro rfl; exact n3 rfl) k3, zero_mul]
          rw [second, add_zero] at hz
          exact mul_ne_zero hvn hA hz
        · rw [step_off_three a hS α _ v hd] at hz
          exact mul_ne_zero hvn hA hz
    -- the greatest label of `u` is `1`
    by_contra hne
    obtain ⟨n, hn, top⟩ := exists_max_image u.support id (Finsupp.support_nonempty_iff.mpr hne)
    have pn := (hu n hn).1
    have beyond (k : ℕ) (hk : n < k) : u k = 0 := by
      by_contra h0
      exact absurd (top k (Finsupp.mem_support_iff.mpr h0)) (not_le.mpr hk)
    have long : (a.A 3).eval (α ^ (2 ^ 0 * n)) ≠ 0 := by
      intro z0
      rw [h3] at z0
      have := root_long hα z0
      have hc := (hu n hn).2
      rw [pow_zero, one_mul] at this
      subst this
      norm_num at hc
    have v3 : v (3 * n) = u n * (a.A 3).eval (α ^ (2 ^ 0 * n)) := by
      rw [hvdef, step_mul_three a hS, beyond (3 * n) (by omega), zero_mul, zero_add]
    have n1 : n = 1 := by
      by_contra h0
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hn) long (v3 ▸ supp (3 * n) (by omega) (by omega))
    subst n1
    have v1 : v 1 = u 1 * (a.A 1).eval (α ^ (2 ^ 0 * 1)) := by
      rw [hvdef, step_off_three a hS α 0 u (by norm_num)]
    have hz := DFunLike.congr_fun z (3 * 1)
    rw [step_mul_three a hS, v3, v1, Finsupp.zero_apply, h1, h3] at hz
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_ofNat, pow_zero, mul_one, pow_one] at hz
    norm_num at hz
    have h2 : α ^ 2 = 1 / 3 := by linear_combination (1 / 3 : K) * hα
    have h6 : α ^ 6 = 1 / 27 := by
      rw [show α ^ 6 = (α ^ 2) ^ 3 by ring, h2]
      norm_num
    rw [h2, h6] at hz
    obtain ⟨e, ne⟩ := root_number hα
    rw [← e] at ne
    refine mul_ne_zero (Finsupp.mem_support_iff.mp hn) ne ?_
    linear_combination hz
  induction h with
  | zero =>
    intro u _ z
    rwa [transportMap_zero, LinearMap.id_apply] at z
  | succ h ih =>
    by_cases e : h = 1
    · subst e
      exact two
    · intro u hu z
      rw [transportMap_succ, LinearMap.comp_apply] at z
      exact ih u hu (step_injective a hS α h (pivot h e) (validRow_transport a α h hu) z)

end Root

/-- **The regression example.** `q = 2`, `ℓ = 3`, `A = (1-z)(1-3z)`, `B = 1 - 27z`, `F` the solution of the equation of page 2.

* The values `F((1/3)^n)`, `n` odd, are dependent.
* For `α` with `α² = 1/3`, in particular `α = 1/√3`, the family `(θ^j F)(α^n)`, `j ≥ 0`, `n` odd, is independent over
  `ℚ̄`.

So independence at a single point `α` is not equivalent to the absence of pairs `(β,k)` with `β` a power of `α`.

Uses: OpenAI library (through Theorem A.1), only for the second assertion. -/
theorem regression {F : ℂ → ℂ} (hF : IsSolution 2 3 exA (exB 3) F) :
    (¬ AlgebraicIndependent Qbar
      (fun n : {n : ℕ // 0 < n ∧ Nat.Coprime n 2} => F ((1 / 3 : ℂ) ^ n.val))) ∧
    ∀ α : ℂ, α ^ 2 = 1 / 3 → AlgebraicIndependent Qbar
      (fun u : ℕ × {n : ℕ // 0 < n ∧ Nat.Coprime n 2} => eulerDeriv^[u.1] F (α ^ u.2.val)) := by
  refine ⟨dependent_at_third_values hF, fun α hα => ?_⟩
  have third : IsAlgebraic ℚ (1 / 3 : ℂ) := by
    have h := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 / 3)
    rwa [map_div₀, map_one, map_ofNat] at h
  have alg : IsAlgebraic ℚ α := IsAlgebraic.of_pow two_pos (by rw [hα]; exact third)
  let x : Qbar := ⟨α, mem_algebraicClosure_iff.mpr alg⟩
  have hx : 3 * x ^ 2 = 1 := Subtype.ext (by
    change (3 : ℂ) * α ^ 2 = 1
    rw [hα]
    norm_num)
  obtain ⟨f, hf⟩ := exists_scalar (K := Qbar) (q := 2) (le_refl 2) exA_good (exB_good 3)
  have lA : liftP Qbar exA = (1 - Polynomial.X) * (1 - 3 * Polynomial.X) := by simp [liftP, exA]
  have lB : liftP Qbar (exB 3) = 1 - 27 * Polynomial.X := by
    simp [liftP, exB]
    norm_num
  have nA : liftP Qbar exA ≠ 0 := by
    rw [lA]
    intro h
    simpa using congrArg (Polynomial.eval 0) h
  have nB : liftP Qbar (exB 3) ≠ 0 := by
    rw [lB]
    intro h
    simpa using congrArg (Polynomial.eval 0) h
  have hc : Nat.Coprime 2 3 := by norm_num
  let e := openingEquation (le_refl 2) hc nA nB hf
  have deep : DeepJets e := openingEquation_deep (le_refl 2) hc exA_good (exB_good 3) exA_red
    (exB_red (by norm_num)) hf nA nB
  have hd : disk x := root_disk hx
  obtain ⟨h, ai⟩ := (deep x hd).exists
  have full : FullRowRank e.a x h := by
    refine regression_fullRowRank e.a rfl ?_ ?_ hx h
    · change (if (1 : ℕ) = 1 then liftP Qbar exA else liftP Qbar (exB 3)) = _
      rw [ite_eq_left rfl, lA]
    · change (if (3 : ℕ) = 1 then liftP Qbar exA else liftP Qbar (exB 3)) = _
      rw [ite_eq_right (by norm_num), lB]
  exact (family_iff (le_refl 2) exA_good (exB_good 3) hF hf x hd).mpr (jets_of_level e hd h ai full)

end CandidateII.Zeros
