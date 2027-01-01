import Mathlib

/-!
# Dilations as Dirichlet convolution (Article II, Theorem 5.6, step 1)

A power series with zero constant term over `K` is identified with the
arithmetic function of its coefficients. Dirichlet convolution with the
function supported at `d` is the dilation `V_d f(z) = f(z^d)`
(`toSeries_dil_mul`). The constant symbols `T = a + b V_ℓ + ℓ Σ c_d V_d` are
finitely supported elements of this commutative ring, and the geometric
series `Θ_{0,1} = z/(1-z)` is the zeta function (`toSeries_theta`).
The ring is a domain (`instIsDomain`), which is what the return to the
given lists uses. The value at a complex point `β` is `∑' n, f(n) β^n`,
the convention of `II106.valAt`; `PolyBounded` coefficients make it converge
on the open unit disc, and `ev_mul_of_suppIn` evaluates a finite combination
of dilations.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Finset

variable {K : Type*} [Field K]

/-- The element `Σ_d P(d) V_d` of the dilation algebra; the entry at `0` is dropped. -/
def op (P : ℕ →₀ ℚ) : ArithmeticFunction K :=
  ⟨fun n => if n = 0 then 0 else (P n : K), by simp⟩

theorem op_apply (P : ℕ →₀ ℚ) (n : ℕ) :
    (op P : ArithmeticFunction K) n = if n = 0 then 0 else (P n : K) := rfl

/-- The dilation `V_d`. -/
def dil (d : ℕ) : ArithmeticFunction K := op (Finsupp.single d 1)

theorem dil_apply (d n : ℕ) :
    (dil d : ArithmeticFunction K) n = if n = 0 then 0 else if n = d then 1 else 0 := by
  unfold dil
  rw [op_apply, Finsupp.single_apply]
  by_cases h : n = d
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The series `Θ_{0,1} = z/(1-z)`: all coefficients of positive index are one. -/
def theta : ArithmeticFunction K := ↑ArithmeticFunction.zeta

theorem theta_apply (n : ℕ) : (theta : ArithmeticFunction K) n = if n = 0 then 0 else 1 := by
  unfold theta
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  split_ifs <;> simp

/-- Support contained in a finite set. -/
def SuppIn (s : Finset ℕ) (a : ArithmeticFunction K) : Prop := ∀ n ∉ s, a n = 0

theorem suppIn_op (P : ℕ →₀ ℚ) : SuppIn P.support (op P : ArithmeticFunction K) := by
  intro n hn
  rw [op_apply, Finsupp.notMem_support_iff.mp hn]
  simp

theorem suppIn_dil (d : ℕ) : SuppIn {d} (dil d : ArithmeticFunction K) := by
  intro n hn
  rw [Finset.mem_singleton] at hn
  rw [dil_apply]
  simp [hn]

/-- Dirichlet product with a finitely supported factor. -/
theorem mul_apply_of_suppIn {a : ArithmeticFunction K} {s : Finset ℕ} (hs : SuppIn s a)
    (f : ArithmeticFunction K) (n : ℕ) :
    (a * f) n = ∑ d ∈ s, if d ∣ n then a d * f (n / d) else 0 := by
  classical
  have hd := Nat.sum_divisorsAntidiagonal (fun x y => a x * f y) (n := n)
  rw [ArithmeticFunction.mul_apply, hd]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact Nat.mem_divisors.mpr ⟨hd.2, hn.ne'⟩
    · intro d hd hnot
      have hds : d ∉ s := fun h => hnot (Finset.mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hd).1⟩)
      rw [hs d hds, zero_mul]

theorem dil_mul_apply {d : ℕ} (hd : d ≠ 0) (f : ArithmeticFunction K) (n : ℕ) :
    ((dil d : ArithmeticFunction K) * f) n = if d ∣ n then f (n / d) else 0 := by
  rw [mul_apply_of_suppIn (suppIn_dil d), Finset.sum_singleton, dil_apply]
  simp [hd]

/-- The support of a Dirichlet product. -/
theorem support_mul_subset (a b : ArithmeticFunction K) :
    Function.support (a * b) ⊆
      Set.image2 (· * ·) (Function.support a) (Function.support b) := by
  intro n hn
  rw [Function.mem_support, ArithmeticFunction.mul_apply] at hn
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  exact ⟨x.1, left_ne_zero_of_mul hne, x.2, right_ne_zero_of_mul hne, hx'.1⟩

/-- Support in a set of labels closed under multiplication. -/
theorem support_mul_of {S : Set ℕ} (hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    {a b : ArithmeticFunction K} (ha : Function.support a ⊆ S) (hb : Function.support b ⊆ S) :
    Function.support (a * b) ⊆ S := by
  intro n hn
  obtain ⟨x, hx, y, hy, rfl⟩ := support_mul_subset a b hn
  exact hS x (ha hx) y (hb hy)

theorem support_sub_of {S : Set ℕ} {a b : ArithmeticFunction K}
    (ha : Function.support a ⊆ S) (hb : Function.support b ⊆ S) :
    Function.support (a - b) ⊆ S := by
  intro n hn
  have e : (a - b) n = a n - b n := by
    rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]
  rw [Function.mem_support, e] at hn
  by_contra h
  exact hn (by rw [Function.notMem_support.mp (fun h' => h (ha h')),
    Function.notMem_support.mp (fun h' => h (hb h')), sub_zero])

theorem support_add_of {S : Set ℕ} {a b : ArithmeticFunction K}
    (ha : Function.support a ⊆ S) (hb : Function.support b ⊆ S) :
    Function.support (a + b) ⊆ S := by
  intro n hn
  rw [Function.mem_support, ArithmeticFunction.add_apply] at hn
  by_contra h
  exact hn (by rw [Function.notMem_support.mp (fun h' => h (ha h')),
    Function.notMem_support.mp (fun h' => h (hb h')), add_zero])

theorem support_one_subset {S : Set ℕ} (h1 : 1 ∈ S) :
    Function.support (1 : ArithmeticFunction K) ⊆ S := by
  intro n hn
  rw [Function.mem_support, ArithmeticFunction.one_apply] at hn
  by_cases h : n = 1
  · rw [h]; exact h1
  · exact absurd (ite_eq_right h) hn

theorem support_prod_of {S : Set ℕ} (hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (h1 : 1 ∈ S)
    {ι : Type*} (s : Finset ι) (a : ι → ArithmeticFunction K)
    (ha : ∀ i ∈ s, Function.support (a i) ⊆ S) :
    Function.support ⇑(∏ i ∈ s, a i : ArithmeticFunction K) ⊆ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using support_one_subset (K := K) h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact support_mul_of hS (ha i (Finset.mem_insert_self i s))
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem support_op_subset (P : ℕ →₀ ℚ) :
    Function.support (op P : ArithmeticFunction K) ⊆ ↑P.support := by
  intro n hn
  by_contra h
  exact hn (suppIn_op P n h)

theorem support_dil_subset (d : ℕ) :
    Function.support (dil d : ArithmeticFunction K) ⊆ {d} := by
  intro n hn
  by_contra h
  exact hn (suppIn_dil d n (by simpa using h))

/-- A finite support gives a finite set containing it. -/
theorem suppIn_of_finite {a : ArithmeticFunction K} (h : (Function.support a).Finite) :
    SuppIn h.toFinset a := by
  intro n hn
  by_contra h'
  exact hn (h.mem_toFinset.mpr h')

theorem finite_support_mul {a b : ArithmeticFunction K}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite) :
    (Function.support (a * b)).Finite :=
  (Set.Finite.image2 _ ha hb).subset (support_mul_subset a b)

/-! ### The ring is a domain -/

private theorem eq_of_le_of_mul {m k x y : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h1 : m ≤ x) (h2 : k ≤ y) (e : x * y = m * k) : x = m ∧ y = k := by
  have hx : x ≤ m := by
    by_contra h
    push Not at h
    have : m * k < x * y := by nlinarith
    rw [e] at this
    exact lt_irrefl _ this
  have hy : y ≤ k := by
    by_contra h
    push Not at h
    have : m * k < x * y := by nlinarith
    rw [e] at this
    exact lt_irrefl _ this
  exact ⟨le_antisymm hx h1, le_antisymm hy h2⟩

theorem mul_ne_zero_of_ne {a b : ArithmeticFunction K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  classical
  have ea : ∃ n, a n ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (ArithmeticFunction.ext h)
  have eb : ∃ n, b n ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (ArithmeticFunction.ext h)
  have hm : a (Nat.find ea) ≠ 0 := Nat.find_spec ea
  have hk : b (Nat.find eb) ≠ 0 := Nat.find_spec eb
  have m0 : 0 < Nat.find ea := by
    rcases Nat.eq_zero_or_pos (Nat.find ea) with h | h
    · rw [h, ArithmeticFunction.map_zero] at hm; exact absurd rfl hm
    · exact h
  have k0 : 0 < Nat.find eb := by
    rcases Nat.eq_zero_or_pos (Nat.find eb) with h | h
    · rw [h, ArithmeticFunction.map_zero] at hk; exact absurd rfl hk
    · exact h
  intro hab
  have key : (a * b) (Nat.find ea * Nat.find eb) = a (Nat.find ea) * b (Nat.find eb) := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (Nat.find ea, Nat.find eb)]
    · intro x hx hxne
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      by_contra hne
      have l1 : Nat.find ea ≤ x.1 := Nat.find_min' ea (left_ne_zero_of_mul hne)
      have l2 : Nat.find eb ≤ x.2 := Nat.find_min' eb (right_ne_zero_of_mul hne)
      obtain ⟨e1, e2⟩ := eq_of_le_of_mul m0 k0 l1 l2 hx'.1
      exact hxne (Prod.ext e1 e2)
    · intro h
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos m0 k0).ne'⟩) h
  have h0 : (a * b) (Nat.find ea * Nat.find eb) = 0 := by rw [hab]; rfl
  rw [key] at h0
  exact mul_ne_zero hm hk h0

instance : Nontrivial (ArithmeticFunction K) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : ArithmeticFunction K => f 1) h
    simp at this⟩⟩

instance : NoZeroDivisors (ArithmeticFunction K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_contra hne
    push Not at hne
    exact mul_ne_zero_of_ne hne.1 hne.2 h

instance instIsDomain : IsDomain (ArithmeticFunction K) := NoZeroDivisors.to_isDomain _

theorem op_injective [CharZero K] {P Q : ℕ →₀ ℚ} (hP : ∀ d ∈ P.support, d ≠ 0)
    (hQ : ∀ d ∈ Q.support, d ≠ 0) (h : (op P : ArithmeticFunction K) = op Q) : P = Q := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finsupp.notMem_support_iff.mp (fun h' => hP 0 h' rfl),
      Finsupp.notMem_support_iff.mp (fun h' => hQ 0 h' rfl)]
  · have := congrArg (fun f : ArithmeticFunction K => f n) h
    simp only [op_apply, hn.ne', ite_false] at this
    exact_mod_cast this

/-! ### Power series -/

/-- The power series with the given coefficients. -/
def toSeries (f : ArithmeticFunction K) : PowerSeries K := PowerSeries.mk fun n => f n

theorem toSeries_add (f g : ArithmeticFunction K) :
    toSeries (f + g) = toSeries f + toSeries g := by
  ext n
  simp [toSeries, ArithmeticFunction.add_apply]

theorem toSeries_dil_mul {d : ℕ} (hd : d ≠ 0) (f : ArithmeticFunction K) :
    toSeries ((dil d : ArithmeticFunction K) * f) = PowerSeries.expand d hd (toSeries f) := by
  ext n
  rw [toSeries, PowerSeries.coeff_mk, dil_mul_apply hd, PowerSeries.coeff_expand, toSeries]
  simp only [PowerSeries.coeff_mk]

/-- `V_d` on power series; `d = 0` gives zero. -/
def dilate (d : ℕ) (φ : PowerSeries K) : PowerSeries K :=
  if h : d = 0 then 0 else PowerSeries.expand d h φ

theorem coeff_dilate {d : ℕ} (hd : d ≠ 0) (φ : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (dilate d φ) = if d ∣ n then PowerSeries.coeff (n / d) φ else 0 := by
  rw [dilate, dite_eq_right hd, PowerSeries.coeff_expand]

theorem toSeries_op_mul [CharZero K] (P : ℕ →₀ ℚ) (hP : ∀ d ∈ P.support, d ≠ 0)
    (f : ArithmeticFunction K) :
    toSeries (op P * f) =
      ∑ d ∈ P.support, PowerSeries.C (P d : K) * dilate d (toSeries f) := by
  ext n
  rw [toSeries, PowerSeries.coeff_mk, mul_apply_of_suppIn (suppIn_op P), map_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [PowerSeries.coeff_C_mul, coeff_dilate (hP d hd), op_apply, ite_eq_right (hP d hd)]
  split_ifs <;> simp [toSeries]

theorem toSeries_dil_mul' {d : ℕ} (hd : d ≠ 0) (f : ArithmeticFunction K) :
    toSeries ((dil d : ArithmeticFunction K) * f) = dilate d (toSeries f) := by
  rw [toSeries_dil_mul hd, dilate, dite_eq_right hd]

/-- `Θ_{0,1} = z/(1-z)`. -/
theorem toSeries_theta :
    (1 - PowerSeries.X) * toSeries (theta : ArithmeticFunction K) = PowerSeries.X := by
  ext n
  rw [sub_mul, one_mul, map_sub, toSeries, PowerSeries.coeff_mk, theta_apply,
    PowerSeries.coeff_X]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, theta_apply]
    rcases n with _ | n <;> simp

/-! ### Values -/

variable {Ω : Type*} [NormedField Ω] [Algebra K Ω]

/-- The value at `β` of the series with coefficients `f`. -/
def ev (f : ArithmeticFunction K) (β : Ω) : Ω := ∑' n, algebraMap K Ω (f n) * β ^ n

variable (Ω) in
/-- Coefficients of polynomial growth. -/
def PolyBounded (f : ArithmeticFunction K) : Prop :=
  ∃ (M : ℝ) (E : ℕ), 0 ≤ M ∧ ∀ n, ‖algebraMap K Ω (f n)‖ ≤ M * (n : ℝ) ^ E

theorem PolyBounded.summable [CompleteSpace Ω] {f : ArithmeticFunction K} (hf : PolyBounded Ω f) {β : Ω}
    (hβ : ‖β‖ < 1) : Summable (fun n => algebraMap K Ω (f n) * β ^ n) := by
  obtain ⟨M, E, _, hb⟩ := hf
  have hg : Summable (fun n : ℕ => M * ((n : ℝ) ^ E * ‖β‖ ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one E (by rwa [norm_norm])).mul_left M
  refine Summable.of_norm_bounded hg (fun n => ?_)
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb n) (by positivity)

theorem ev_add {f g : ArithmeticFunction K} {β : Ω}
    (hf : Summable (fun n => algebraMap K Ω (f n) * β ^ n))
    (hg : Summable (fun n => algebraMap K Ω (g n) * β ^ n)) :
    ev (f + g) β = ev f β + ev g β := by
  unfold ev
  simp only [ArithmeticFunction.add_apply, map_add, add_mul]
  exact hf.tsum_add hg

/-- Value of a finite combination of dilations applied to `f`. -/
theorem ev_mul_of_suppIn {a : ArithmeticFunction K} {s : Finset ℕ} (hs : SuppIn s a)
    (f : ArithmeticFunction K) (β : Ω)
    (hf : ∀ d ∈ s, d ≠ 0 → Summable (fun n => algebraMap K Ω (f n) * (β ^ d) ^ n)) :
    ev (a * f) β = ∑ d ∈ s, algebraMap K Ω (a d) * ev f (β ^ d) := by
  classical
  unfold ev
  have term (n : ℕ) : algebraMap K Ω ((a * f) n) * β ^ n =
      ∑ d ∈ s, (if d ∣ n then algebraMap K Ω (a d) * algebraMap K Ω (f (n / d)) * β ^ n
        else 0) := by
    rw [mul_apply_of_suppIn hs, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs <;> simp [map_mul]
  simp_rw [term]
  have piece (d : ℕ) (hd : d ∈ s) :
      HasSum (fun n => if d ∣ n then
          algebraMap K Ω (a d) * algebraMap K Ω (f (n / d)) * β ^ n else 0)
        (algebraMap K Ω (a d) * ∑' m, algebraMap K Ω (f m) * (β ^ d) ^ m) := by
    rcases Nat.eq_zero_or_pos d with rfl | dpos
    · simp only [ArithmeticFunction.map_zero, _root_.map_zero, zero_mul, ite_self]
      exact hasSum_zero
    · have hi : Function.Injective (fun m : ℕ => d * m) :=
        fun x y h => Nat.eq_of_mul_eq_mul_left dpos h
      rw [← hi.hasSum_iff]
      · have e : ((fun n => if d ∣ n then
            algebraMap K Ω (a d) * algebraMap K Ω (f (n / d)) * β ^ n else 0) ∘
              fun m => d * m) =
            fun m => algebraMap K Ω (a d) * (algebraMap K Ω (f m) * (β ^ d) ^ m) := by
          funext m
          simp only [Function.comp_apply, dvd_mul_right, ite_true,
            Nat.mul_div_cancel_left m dpos, pow_mul]
          ring
        rw [e]
        exact (hf d hd dpos.ne').hasSum.mul_left _
      · intro n hn
        exact ite_eq_right (fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩)
  exact (hasSum_sum piece).tsum_eq

theorem ev_dil_mul {d : ℕ} (hd : d ≠ 0) (f : ArithmeticFunction K) (β : Ω)
    (hf : Summable (fun n => algebraMap K Ω (f n) * (β ^ d) ^ n)) :
    ev ((dil d : ArithmeticFunction K) * f) β = ev f (β ^ d) := by
  rw [ev_mul_of_suppIn (suppIn_dil d) f β (fun e he _ => by
    rw [Finset.mem_singleton] at he; rw [he]; exact hf), Finset.sum_singleton, dil_apply]
  simp [hd]

theorem ev_theta [CompleteSpace Ω] {β : Ω} (hβ : ‖β‖ < 1) : ev (theta : ArithmeticFunction K) β = β / (1 - β) := by
  unfold ev
  have hs : Summable (fun n => algebraMap K Ω ((theta : ArithmeticFunction K) n) * β ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg β) hβ)
      (fun n => ?_)
    rw [theta_apply]
    split_ifs
    · simp only [_root_.map_zero, zero_mul, norm_zero]; positivity
    · simp only [map_one, one_mul, norm_pow, le_refl]
  rw [hs.tsum_eq_zero_add]
  have e0 : algebraMap K Ω ((theta : ArithmeticFunction K) 0) * β ^ 0 = 0 := by simp
  have e1 : (fun n : ℕ => algebraMap K Ω ((theta : ArithmeticFunction K) (n + 1)) * β ^ (n + 1))
      = fun n => β ^ n * β := by
    funext n
    rw [theta_apply, ite_eq_right (Nat.succ_ne_zero n), map_one, one_mul, pow_succ]
  rw [e0, e1, zero_add, tsum_mul_right, tsum_geometric_of_norm_lt_one hβ]
  ring

theorem polyBounded_theta : PolyBounded Ω (theta : ArithmeticFunction K) := by
  refine ⟨1, 0, zero_le_one, fun n => ?_⟩
  rw [theta_apply]
  split_ifs <;> simp

theorem polyBounded_zero : PolyBounded Ω (0 : ArithmeticFunction K) :=
  ⟨0, 0, le_rfl, fun n => by simp⟩

theorem PolyBounded.add {f g : ArithmeticFunction K} (hf : PolyBounded Ω f) (hg : PolyBounded Ω g) :
    PolyBounded Ω (f + g) := by
  obtain ⟨M, E, hM, hb⟩ := hf
  obtain ⟨M', E', hM', hb'⟩ := hg
  refine ⟨M + M', max E E', add_nonneg hM hM', fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [ArithmeticFunction.map_zero, _root_.map_zero, norm_zero]
    exact mul_nonneg (add_nonneg hM hM') (pow_nonneg (Nat.cast_nonneg _) _)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ArithmeticFunction.add_apply, map_add]
  calc ‖algebraMap K Ω (f n) + algebraMap K Ω (g n)‖
      ≤ ‖algebraMap K Ω (f n)‖ + ‖algebraMap K Ω (g n)‖ := norm_add_le _ _
    _ ≤ M * (n : ℝ) ^ E + M' * (n : ℝ) ^ E' := add_le_add (hb n) (hb' n)
    _ ≤ M * (n : ℝ) ^ max E E' + M' * (n : ℝ) ^ max E E' :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hM)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hM')
    _ = (M + M') * (n : ℝ) ^ max E E' := by ring

private theorem norm_mul_le_of_suppIn {a : ArithmeticFunction K} {s : Finset ℕ}
    (hs : SuppIn s a) (f : ArithmeticFunction K) (n : ℕ) :
    ‖algebraMap K Ω ((a * f) n)‖ ≤
      ∑ d ∈ s, ‖algebraMap K Ω (a d)‖ * ‖algebraMap K Ω (f (n / d))‖ := by
  rw [mul_apply_of_suppIn hs, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => ?_))
  split_ifs
  · exact le_of_eq (by rw [map_mul, norm_mul])
  · simp only [_root_.map_zero, norm_zero]
    positivity

theorem PolyBounded.mul_of_suppIn {a f : ArithmeticFunction K} {s : Finset ℕ} (hs : SuppIn s a)
    (hf : PolyBounded Ω f) : PolyBounded Ω (a * f) := by
  obtain ⟨M, E, hM, hb⟩ := hf
  refine ⟨(∑ d ∈ s, ‖algebraMap K Ω (a d)‖) * M, E,
    mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hM, fun n => ?_⟩
  refine (norm_mul_le_of_suppIn hs f n).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (hb (n / d)).trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self n d) E

/-- Coefficient growth for a solution of `w = g + V_q P w`, `q ≥ 2`. -/
theorem polyBounded_of_eq {q : ℕ} (hq : 2 ≤ q) {a g w : ArithmeticFunction K} {s : Finset ℕ}
    (hs : SuppIn s a) (hg : PolyBounded Ω g) (hw : w = g + dil q * (a * w)) :
    PolyBounded Ω w := by
  obtain ⟨Mg, Eg, hMg, bg⟩ := hg
  set S : ℝ := ∑ d ∈ s, ‖algebraMap K Ω (a d)‖ with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℕ, 2 * S < 2 ^ E0 := pow_unbounded_of_one_lt (2 * S) one_lt_two
  have hq0 : q ≠ 0 := by omega
  have hM : 0 ≤ 2 * Mg := mul_nonneg zero_le_two hMg
  refine ⟨2 * Mg, max Eg E0, hM, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | npos
    · simp only [ArithmeticFunction.map_zero, _root_.map_zero, norm_zero]
      exact mul_nonneg hM (pow_nonneg (Nat.cast_nonneg _) _)
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast npos
    have half : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have e1 : n / q ≤ n / 2 := Nat.div_le_div_left hq (by norm_num)
      have e2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
      exact (Nat.cast_le.mpr e1).trans e2
    have lt : n / q < n := Nat.div_lt_self npos (by omega)
    have nE : (0 : ℝ) ≤ (n : ℝ) ^ max Eg E0 := pow_nonneg (Nat.cast_nonneg _) _
    have hrec : ‖algebraMap K Ω (((dil q : ArithmeticFunction K) * (a * w)) n)‖ ≤
        S * (2 * Mg) * ((n : ℝ) / 2) ^ max Eg E0 := by
      rw [dil_mul_apply hq0]
      split_ifs with hdv
      · refine (norm_mul_le_of_suppIn hs w (n / q)).trans ?_
        rw [hSdef, mul_assoc, Finset.sum_mul]
        refine Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        have hlt : n / q / d < n := lt_of_le_of_lt (Nat.div_le_self _ _) lt
        refine (ih _ hlt).trans (mul_le_mul_of_nonneg_left ?_ hM)
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
        exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans half
      · simp only [_root_.map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hS hM) (pow_nonneg (by positivity) _)
    have pw : ((n : ℝ) / 2) ^ max Eg E0 = (n : ℝ) ^ max Eg E0 / 2 ^ max Eg E0 := div_pow _ _ _
    have h2E : (2 : ℝ) ^ E0 ≤ 2 ^ max Eg E0 := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have hS' : S ≤ 2 ^ max Eg E0 / 2 := by linarith
    have gE : ‖algebraMap K Ω (g n)‖ ≤ Mg * (n : ℝ) ^ max Eg E0 :=
      (bg n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hMg)
    have key : S * (2 * Mg) * ((n : ℝ) / 2) ^ max Eg E0 ≤ Mg * (n : ℝ) ^ max Eg E0 := by
      have h2pos : (0 : ℝ) < 2 ^ max Eg E0 := by positivity
      rw [pw, mul_div_assoc', div_le_iff₀ h2pos]
      calc S * (2 * Mg) * (n : ℝ) ^ max Eg E0
          ≤ (2 ^ max Eg E0 / 2) * (2 * Mg) * (n : ℝ) ^ max Eg E0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS' hM) nE
        _ = Mg * (n : ℝ) ^ max Eg E0 * 2 ^ max Eg E0 := by ring
    calc ‖algebraMap K Ω (w n)‖
        = ‖algebraMap K Ω (g n) + algebraMap K Ω (((dil q : ArithmeticFunction K) * (a * w)) n)‖ := by
          rw [← map_add, ← ArithmeticFunction.add_apply, ← hw]
      _ ≤ ‖algebraMap K Ω (g n)‖ + ‖algebraMap K Ω (((dil q : ArithmeticFunction K) * (a * w)) n)‖ := norm_add_le _ _
      _ ≤ Mg * (n : ℝ) ^ max Eg E0 + Mg * (n : ℝ) ^ max Eg E0 :=
          add_le_add gE (hrec.trans key)
      _ = 2 * Mg * (n : ℝ) ^ max Eg E0 := by ring

end CandidateII.Mixed
