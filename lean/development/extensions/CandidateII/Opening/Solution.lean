import CandidateII.Bridge.Functions

/-!
# The equations `f = R + ∑_{d ∈ D} a_d V_d f` of Article II

Section 1, "Lifting after dilation" (label `main:general`). `D` is a finite set of integers `d ≥ 2`, `a_d ∈ K[z]`, and `R ∈ K(z)` is
regular on the open unit disc with `R(0) = 0`.

* `general_equation`: there is exactly one solution in `zK[[z]]`, it converges on the open unit disc, its sum is holomorphic there
  and satisfies the equation there.
* `dilates_mem`: `V_n f ∈ 𝓕_D` for `f ∈ 𝓕_D` and `n ≥ 1`, with `V_n R` and `V_n a_d` in place of `R` and `a_d`.

No external input. `K` is any field of characteristic zero with a map to `ℂ`; in the article `K = ℚ̄`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Opening
open PowerSeries II105 II107
open CandidateII.Bridge (fn Disc)

variable {K : Type} [Field K]

/-- `V_d f = f(z^d)`. -/
def dil (d : ℕ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => if d ∣ n then coeff (n / d) f else 0

theorem dil_eq {d : ℕ} (hd : d ≠ 0) (f : PowerSeries K) : dil d f = expand d hd f := by
  ext n
  rw [dil, coeff_mk, coeff_expand]

theorem dil_dil {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (f : PowerSeries K) :
    dil m (dil n f) = dil (m * n) f := by
  rw [dil_eq hm, dil_eq hn, dil_eq (mul_ne_zero hm hn), expand_mul]

/-- The right-hand side of the equation as an operator on power series. -/
def rhs (D : Finset ℕ) (a : ℕ → Polynomial K) (R f : PowerSeries K) : PowerSeries K :=
  R + ∑ d ∈ D, (a d : PowerSeries K) * dil d f

/-- **Equation (`main:general`)** for a series `f` with `f(0) = 0`. -/
def GeneralEq (D : Finset ℕ) (a : ℕ → Polynomial K) (R f : PowerSeries K) : Prop :=
  constantCoeff f = 0 ∧ f = R + ∑ d ∈ D, (a d : PowerSeries K) * dil d f

/-! ## The formal solution -/

section Formal
variable {D : Finset ℕ} {a : ℕ → Polynomial K} {R : PowerSeries K}

theorem agree_step (hD : ∀ d ∈ D, 2 ≤ d) {f g : PowerSeries K} (f0 : constantCoeff f = 0)
    (g0 : constantCoeff g = 0) {n : ℕ} (h : ∀ m < n, coeff m f = coeff m g) :
    ∀ m < n + 1, coeff m (rhs D a R f) = coeff m (rhs D a R g) := by
  intro m hm
  simp only [rhs, map_add, map_sum, coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun ij hij => ?_
  congr 1
  simp only [dil, coeff_mk]
  split_ifs with dv
  · rcases Nat.eq_zero_or_pos ij.2 with h0 | pos
    · rw [h0, Nat.zero_div, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, f0, g0]
    · have s := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have l := Nat.div_lt_self pos (hD d hd)
      exact h _ (by omega)
  · rfl

theorem rhs_zero (R0 : constantCoeff R = 0) {f : PowerSeries K} (f0 : constantCoeff f = 0) :
    constantCoeff (rhs D a R f) = 0 := by
  have h (d : ℕ) : constantCoeff (dil d f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, dil, coeff_mk, ite_eq_left (dvd_zero d), Nat.zero_div,
      coeff_zero_eq_constantCoeff_apply, f0]
  simp [rhs, R0, h]

theorem formal_unique (hD : ∀ d ∈ D, 2 ≤ d) {f g : PowerSeries K} (hf : GeneralEq D a R f)
    (hg : GeneralEq D a R g) : f = g := by
  have h (n : ℕ) : ∀ m < n, coeff m f = coeff m g := by
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      have s := agree_step (a := a) (R := R) hD hf.1 hg.1 ih m hm
      have ef : coeff m f = coeff m (rhs D a R f) := congrArg (coeff m) hf.2
      have eg : coeff m g = coeff m (rhs D a R g) := congrArg (coeff m) hg.2
      rw [ef, s, ← eg]
  ext n
  exact h (n + 1) n (Nat.lt_succ_self n)

theorem formal_exists (hD : ∀ d ∈ D, 2 ≤ d) (R0 : constantCoeff R = 0) :
    ∃ f : PowerSeries K, GeneralEq D a R f := by
  let s : ℕ → PowerSeries K := fun k => (rhs D a R)^[k] 0
  have next (k : ℕ) : s (k + 1) = rhs D a R (s k) := Function.iterate_succ_apply' _ _ _
  have s0 (k : ℕ) : constantCoeff (s k) = 0 := by
    induction k with
    | zero => exact map_zero _
    | succ k ih => rw [next]; exact rhs_zero R0 ih
  have near (k : ℕ) : ∀ m < k + 1, coeff m (s k) = coeff m (s (k + 1)) := by
    induction k with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := by omega
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, s0, s0]
    | succ k ih =>
      rw [next k, next (k + 1)]
      exact agree_step hD (s0 _) (s0 _) ih
  have stable (m j : ℕ) (h : m ≤ j) : coeff m (s j) = coeff m (s m) := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih => rw [← near j m (by omega), ih]
  let f : PowerSeries K := PowerSeries.mk fun m => coeff m (s m)
  have f0 : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply, s0]
  refine ⟨f, f0, ?_⟩
  ext m
  have h := agree_step (a := a) (R := R) hD f0 (s0 m) (n := m) fun i hi => by
    rw [coeff_mk, stable i m hi.le]
  have e := h m (Nat.lt_succ_self m)
  rw [← next, stable m (m + 1) (by omega)] at e
  rw [coeff_mk]
  exact e.symm

end Formal

/-! ## Rational functions without poles in the disc -/

/-- A linear factor with its root outside the disc can be removed. -/
theorem conv_linear {w z : ℂ} (hw : 1 ≤ ‖w‖) (hz : ‖z‖ < 1) {h : PowerSeries ℂ}
    (c : conv z (((Polynomial.X - Polynomial.C w : Polynomial ℂ) : PowerSeries ℂ) * h)) : conv z h := by
  let G : PowerSeries ℂ := PowerSeries.mk fun n => -(w⁻¹) ^ (n + 1)
  have w0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    exact absurd hw (by norm_num)
  have inv : G * ((Polynomial.X - Polynomial.C w : Polynomial ℂ) : PowerSeries ℂ) = 1 := by
    ext n
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, mul_sub, map_sub, coeff_mul_C]
    rcases n with _ | n
    · simp [G, w0]
    · rw [coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
        pow_succ w⁻¹ (n + 1)]
      field_simp
      ring
  have cG : conv z G := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
    have wi : ‖w⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hw
    change ‖coeff n G * z ^ n‖ ≤ ‖z‖ ^ n
    rw [norm_mul, norm_pow, coeff_mk, norm_neg, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) wi)
  have e : h = G * (((Polynomial.X - Polynomial.C w : Polynomial ℂ) : PowerSeries ℂ) * h) := by
    rw [← mul_assoc, inv, one_mul]
  rw [e]
  exact cG.mul c

theorem conv_of_den {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) : ∀ Q : Polynomial ℂ, Q.natDegree = n →
    (∀ w : ℂ, ‖w‖ < 1 → Q.eval w ≠ 0) → ∀ g : PowerSeries ℂ, conv z ((Q : PowerSeries ℂ) * g) →
    conv z g := by
  induction n with
  | zero =>
    intro Q deg no g c
    obtain ⟨x, rfl⟩ : ∃ x, Q = Polynomial.C x := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero deg⟩
    have x0 : x ≠ 0 := by simpa using no 0 (by simp)
    have e : g = ((Polynomial.C x⁻¹ : Polynomial ℂ) : PowerSeries ℂ) *
        (((Polynomial.C x : Polynomial ℂ) : PowerSeries ℂ) * g) := by
      rw [← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.C_mul, inv_mul_cancel₀ x0, Polynomial.C_1,
        Polynomial.coe_one, one_mul]
    rw [e]
    exact (conv.poly _).mul c
  | succ n ih =>
    intro Q deg no g c
    obtain ⟨w, root⟩ := IsAlgClosed.exists_root Q fun h => by
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le
      omega
    obtain ⟨T, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr root
    have T0 : T ≠ 0 := by
      rintro rfl
      simp at deg
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) T0, Polynomial.natDegree_X_sub_C] at deg
    have hw : 1 ≤ ‖w‖ := not_lt.mp fun h => no w h root
    refine ih T (by omega) (fun u hu h => no u hu (by rw [Polynomial.eval_mul, h, mul_zero])) g ?_
    rw [Polynomial.coe_mul, mul_assoc] at c
    exact conv_linear hw hz c

variable [CharZero K] [Algebra K ℂ]

/-- `R` is the Taylor series at `0` of a rational function `N/Q ∈ K(z)` without poles in the open unit disc. -/
def RegularOnDisc (R : PowerSeries K) : Prop :=
  ∃ N Q : Polynomial K, (∀ w : ℂ, ‖w‖ < 1 → Polynomial.aeval w Q ≠ 0) ∧ (Q : PowerSeries K) * R = N

omit [CharZero K] in
theorem conv_regular {R : PowerSeries K} (reg : RegularOnDisc R) {z : ℂ} (hz : ‖z‖ < 1) : conv z R := by
  obtain ⟨N, Q, no, eq⟩ := reg
  have h := congrArg (PowerSeries.map (algebraMap K ℂ)) eq
  rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at h
  have c : conv z (PowerSeries.map (algebraMap K ℂ) R) := by
    refine conv_of_den hz _ (Q.map (algebraMap K ℂ)) rfl (fun w hw => ?_) _ ?_
    · rw [Polynomial.eval_map_algebraMap]
      exact no w hw
    · rw [h]
      exact conv.poly _
  refine c.congr fun n => ?_
  simp only [term, coeff_map]
  rfl

/-! ## Convergence of the solution -/

section Converge
variable {D : Finset ℕ} {a : ℕ → Polynomial K} {R f : PowerSeries K}

/-- A geometric bound for the coefficients of the solution. -/
theorem coeff_bound (hD : ∀ d ∈ D, 2 ≤ d) (reg : RegularOnDisc R) (hf : GeneralEq D a R f) :
    ∃ C M : ℝ, 0 ≤ C ∧ 1 ≤ M ∧ ∀ n, ‖algebraMap K ℂ (coeff n f)‖ ≤ C * M ^ n := by
  have half : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have sR := conv_regular reg half
  let C : ℝ := ∑' n, ‖term (1 / 2 : ℂ) R n‖
  have C0 : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  have bR (n : ℕ) : ‖algebraMap K ℂ (coeff n R)‖ ≤ C * 2 ^ n := by
    have h : ‖term (1 / 2 : ℂ) R n‖ ≤ C := sR.le_tsum n fun _ _ => norm_nonneg _
    rw [term, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 2⁻¹ by norm_num, inv_pow,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
    exact h
  let A (d : ℕ) : ℝ := ∑' i, ‖algebraMap K ℂ ((a d).coeff i)‖
  have sA (d : ℕ) : Summable fun i => ‖algebraMap K ℂ ((a d).coeff i)‖ := by
    refine (conv.poly (z := 1) (a d)).congr fun i => ?_
    rw [term, one_pow, mul_one, Polynomial.coeff_coe]
  have A0 (d : ℕ) : 0 ≤ A d := tsum_nonneg fun _ => norm_nonneg _
  have SA : 0 ≤ ∑ d ∈ D, A d := Finset.sum_nonneg fun d _ => A0 d
  refine ⟨C, 2 + ∑ d ∈ D, A d, C0, by linarith, ?_⟩
  set M : ℝ := 2 + ∑ d ∈ D, A d with hM
  have M1 : 1 ≤ M := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · rw [coeff_zero_eq_constantCoeff_apply, hf.1, map_zero, norm_zero]
      positivity
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have B0 : 0 ≤ C * M ^ k := by positivity
    have small (d : ℕ) (hd : d ∈ D) (j : ℕ) (hj : j ≤ k + 1) :
        ‖algebraMap K ℂ (coeff j (dil d f))‖ ≤ C * M ^ k := by
      rw [dil, coeff_mk]
      split_ifs with dv
      · rcases Nat.eq_zero_or_pos j with rfl | jp
        · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, hf.1, map_zero, norm_zero]
          exact B0
        · have l := Nat.div_lt_self jp (hD d hd)
          refine (ih _ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ C0)
          exact pow_le_pow_right₀ M1 (by omega)
      · rw [map_zero, norm_zero]
        exact B0
    have each (d : ℕ) (hd : d ∈ D) :
        ‖algebraMap K ℂ (coeff (k + 1) ((a d : PowerSeries K) * dil d f))‖ ≤ A d * (C * M ^ k) := by
      rw [coeff_mul, map_sum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
            ‖algebraMap K ℂ (coeff ij.1 (a d : PowerSeries K) * coeff ij.2 (dil d f))‖
          ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), ‖algebraMap K ℂ ((a d).coeff ij.1)‖ * (C * M ^ k) := by
            refine Finset.sum_le_sum fun ij hij => ?_
            rw [map_mul, norm_mul, Polynomial.coeff_coe]
            have s := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            exact mul_le_mul_of_nonneg_left (small d hd _ (by omega)) (norm_nonneg _)
        _ = (∑ i ∈ Finset.range (k + 1 + 1), ‖algebraMap K ℂ ((a d).coeff i)‖) * (C * M ^ k) := by
            rw [← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        _ ≤ A d * (C * M ^ k) :=
            mul_le_mul_of_nonneg_right ((sA d).sum_le_tsum _ fun _ _ => norm_nonneg _) B0
    have e : coeff (k + 1) f = coeff (k + 1) R +
        ∑ d ∈ D, coeff (k + 1) ((a d : PowerSeries K) * dil d f) := by
      conv_lhs => rw [hf.2]
      rw [map_add, map_sum]
    rw [e, map_add, map_sum]
    have two : (2 : ℝ) ^ k ≤ M ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    calc ‖algebraMap K ℂ (coeff (k + 1) R) +
          ∑ d ∈ D, algebraMap K ℂ (coeff (k + 1) ((a d : PowerSeries K) * dil d f))‖
        ≤ C * 2 ^ (k + 1) + ∑ d ∈ D, A d * (C * M ^ k) :=
          (norm_add_le _ _).trans (add_le_add (bR _) ((norm_sum_le _ _).trans (Finset.sum_le_sum each)))
      _ = 2 * C * 2 ^ k + (∑ d ∈ D, A d) * (C * M ^ k) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ 2 * C * M ^ k + (∑ d ∈ D, A d) * (C * M ^ k) := by gcongr
      _ = C * M ^ (k + 1) := by
          rw [pow_succ, hM]
          ring

theorem atVal_sum {z : ℂ} {D : Finset ℕ} (g : ℕ → PowerSeries K) (v : ℕ → ℂ)
    (h : ∀ d ∈ D, atVal z (g d) (v d)) : atVal z (∑ d ∈ D, g d) (∑ d ∈ D, v d) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := CandidateII.Bridge.atVal_aeval (K := K) z 0
    rwa [Polynomial.coe_zero, map_zero] at h
  | insert d D hd ih =>
    rw [Finset.sum_insert hd, Finset.sum_insert hd]
    exact (h d (Finset.mem_insert_self _ _)).add (ih fun e he => h e (Finset.mem_insert_of_mem he))

theorem conv_step (hD : ∀ d ∈ D, 2 ≤ d) (reg : RegularOnDisc R) (hf : GeneralEq D a R f) {z : ℂ}
    (hz : ‖z‖ < 1) (h : ∀ d ∈ D, conv (z ^ d) f) :
    atVal z f (ev z R + ∑ d ∈ D, Polynomial.aeval z (a d) * fn f (z ^ d)) := by
  have s : atVal z (∑ d ∈ D, (a d : PowerSeries K) * dil d f)
      (∑ d ∈ D, Polynomial.aeval z (a d) * fn f (z ^ d)) := by
    refine atVal_sum _ _ fun d hd => ?_
    have d0 : d ≠ 0 := by
      have := hD d hd
      omega
    have x : atVal z (dil d f) (fn f (z ^ d)) := by
      rw [dil_eq d0]
      exact atVal.expandAt d d0 ⟨h d hd, rfl⟩
    exact (CandidateII.Bridge.atVal_aeval z (a d)).mul x
  have r : atVal z R (ev z R) := ⟨conv_regular reg hz, rfl⟩
  have t := r.add s
  rwa [← hf.2] at t

theorem conv_solution (hD : ∀ d ∈ D, 2 ≤ d) (reg : RegularOnDisc R) (hf : GeneralEq D a R f) {z : ℂ}
    (hz : ‖z‖ < 1) : conv z f := by
  obtain ⟨C, M, C0, M1, bound⟩ := coeff_bound hD reg hf
  have Mp : 0 < M := lt_of_lt_of_le one_pos M1
  have main (k : ℕ) : ∀ z : ℂ, ‖z‖ < 1 → ‖z‖ ^ 2 ^ k < M⁻¹ → conv z f := by
    induction k with
    | zero =>
      intro z _ h
      rw [pow_zero, pow_one] at h
      have lt : M * ‖z‖ < 1 := by
        have := mul_lt_mul_of_pos_left h Mp
        rwa [mul_inv_cancel₀ Mp.ne'] at this
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one (by positivity) lt).mul_left C)
      rw [term, norm_mul, norm_pow, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound n) (by positivity)
    | succ k ih =>
      intro z hz h
      refine (conv_step hD reg hf hz fun d hd => ?_).1
      have d2 := hD d hd
      refine ih (z ^ d) ?_ (lt_of_le_of_lt ?_ h)
      · rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
      · rw [norm_pow, ← pow_mul, pow_succ]
        refine pow_le_pow_of_le_one (norm_nonneg _) hz.le ?_
        rw [mul_comm d]
        exact Nat.mul_le_mul_left _ d2
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr Mp) hz
  exact main n z hz (lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hz.le Nat.lt_two_pow_self.le) hn)

end Converge

/-- **Article II, Section 1, "Lifting after dilation"** (label `main:general`). Let `D` be a finite set of integers `d ≥ 2`,
`a_d ∈ K[z]`, and `R ∈ K(z)` regular on the open unit disc with `R(0) = 0`. The equation `f = R + ∑_{d ∈ D} a_d V_d f` has
exactly one solution in `zK[[z]]`; its series converges absolutely on the open unit disc, its sum is holomorphic there, and it
satisfies the equation there. Uses: none. Difference: none. `R` is given by its Taylor series; the last clause writes it as
`N/Q`. -/
theorem general_equation (D : Finset ℕ) (hD : ∀ d ∈ D, 2 ≤ d) (a : ℕ → Polynomial K) {R : PowerSeries K}
    (reg : RegularOnDisc R) (R0 : constantCoeff R = 0) :
    (∃! f : PowerSeries K, constantCoeff f = 0 ∧ f = R + ∑ d ∈ D, (a d : PowerSeries K) * dil d f) ∧
    ∀ f : PowerSeries K, constantCoeff f = 0 → f = R + ∑ d ∈ D, (a d : PowerSeries K) * dil d f →
      let F : ℂ → ℂ := fun z => ∑' n, algebraMap K ℂ (coeff n f) * z ^ n
      (∀ z : ℂ, ‖z‖ < 1 → Summable fun n => ‖algebraMap K ℂ (coeff n f) * z ^ n‖) ∧
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧ F 0 = 0 ∧
      ∀ N Q : Polynomial K, (∀ w : ℂ, ‖w‖ < 1 → Polynomial.aeval w Q ≠ 0) → (Q : PowerSeries K) * R = N →
        ∀ z : ℂ, ‖z‖ < 1 → F z = Polynomial.aeval z N / Polynomial.aeval z Q +
          ∑ d ∈ D, Polynomial.aeval z (a d) * F (z ^ d) := by
  constructor
  · obtain ⟨f, hf⟩ := formal_exists (a := a) hD R0
    exact ⟨f, hf, fun g hg => formal_unique hD hg hf⟩
  · intro f f0 eq F
    have hf : GeneralEq D a R f := ⟨f0, eq⟩
    have disc : Disc f := fun z hz => conv_solution hD reg hf hz
    refine ⟨disc, CandidateII.Bridge.differentiableOn_fn disc, ?_, fun N Q no h z hz => ?_⟩
    · have h := CandidateII.Bridge.fn_zero f
      rw [coeff_zero_eq_constantCoeff_apply, f0, map_zero] at h
      exact h
    · have pw (d : ℕ) (hd : d ∈ D) : conv (z ^ d) f := by
        refine disc _ ?_
        have := hD d hd
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
      have v := (conv_step hD reg hf hz pw).2
      have q := (CandidateII.Bridge.atVal_aeval z Q).mul (⟨conv_regular reg hz, rfl⟩ : atVal z R (ev z R))
      rw [h] at q
      have n := (CandidateII.Bridge.atVal_aeval z N).2
      have r : ev z R = Polynomial.aeval z N / Polynomial.aeval z Q := by
        rw [eq_div_iff (no z hz), mul_comm, ← q.2, n]
      rw [r] at v
      exact v

/-! ## Dilates of solutions -/

/-- The family `𝓕_D`. -/
def FamilyD (K : Type) [Field K] [Algebra K ℂ] (D : Finset ℕ) : Set (PowerSeries K) :=
  {f | constantCoeff f = 0 ∧ ∃ (a : ℕ → Polynomial K) (R : PowerSeries K), RegularOnDisc R ∧
    constantCoeff R = 0 ∧ f = R + ∑ d ∈ D, (a d : PowerSeries K) * dil d f}

omit [CharZero K] [Algebra K ℂ] in
theorem dil_coe {n : ℕ} (hn : n ≠ 0) (p : Polynomial K) :
    dil n (p : PowerSeries K) = (Polynomial.expand K n p : Polynomial K) := by
  ext m
  rw [dil, coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hn)]

omit [CharZero K] [Algebra K ℂ] in
theorem dil_constant (n : ℕ) {f : PowerSeries K} (f0 : constantCoeff f = 0) : constantCoeff (dil n f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, dil, coeff_mk, ite_eq_left (dvd_zero n), Nat.zero_div,
    coeff_zero_eq_constantCoeff_apply, f0]

omit [CharZero K] in
/-- **Article II, Section 1, "Lifting after dilation"**: replacing `z` by `z^n`, `n ≥ 1`, changes `R` and `a_d` to `V_n R` and
`V_n a_d` and leaves `D` unchanged; so `V_n f ∈ 𝓕_D` for every `f ∈ 𝓕_D`. Uses: none. Difference: none. -/
theorem dilates_mem {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    (∀ (a : ℕ → Polynomial K) (R f : PowerSeries K), f = R + ∑ d ∈ D, (a d : PowerSeries K) * dil d f →
      dil n f = dil n R + ∑ d ∈ D, (Polynomial.expand K n (a d) : PowerSeries K) * dil d (dil n f)) ∧
    ∀ f ∈ FamilyD K D, dil n f ∈ FamilyD K D := by
  have n0 : n ≠ 0 := by omega
  have step (a : ℕ → Polynomial K) (R f : PowerSeries K)
      (eq : f = R + ∑ d ∈ D, (a d : PowerSeries K) * dil d f) :
      dil n f = dil n R + ∑ d ∈ D, (Polynomial.expand K n (a d) : PowerSeries K) * dil d (dil n f) := by
    have h := congrArg (expand n n0) eq
    rw [map_add, map_sum, ← dil_eq, ← dil_eq] at h
    refine h.trans (congrArg (dil n R + ·) (Finset.sum_congr rfl fun d hd => ?_))
    have d0 : d ≠ 0 := by
      have := hD d hd
      omega
    rw [map_mul, ← dil_eq, ← dil_eq, dil_coe n0, dil_dil n0 d0, dil_dil d0 n0, mul_comm n d]
  refine ⟨step, ?_⟩
  rintro f ⟨f0, a, R, ⟨N, Q, no, h⟩, R0, eq⟩
  refine ⟨dil_constant n f0, _, _, ⟨Polynomial.expand K n N, Polynomial.expand K n Q, fun w hw => ?_, ?_⟩,
    dil_constant n R0, step a R f eq⟩
  · rw [Polynomial.expand_aeval]
    refine no _ ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hw n0
  · rw [← dil_coe n0, ← dil_coe n0, ← h, dil_eq n0, dil_eq n0, dil_eq n0, map_mul]

end CandidateII.Opening
end
