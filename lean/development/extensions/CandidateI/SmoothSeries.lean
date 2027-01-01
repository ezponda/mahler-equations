import ArticleOne.I4BaseExamples
import Exact.Operators

/-!
# The smooth series of Section 1 of Article I

`f(z) = Σ_{a,b ≥ 0} z^{2^a 3^b}` (`smoothSeries`, coefficient `1` at the `3`-smooth numbers
`2^a 3^b` and `0` elsewhere). It solves the equation attached to `(1 − X₂)(1 − X₃)`:
`f(z) − f(z²) − f(z³) + f(z⁶) = z` (`smoothSeries_solution`). Its class modulo rational series is
nonzero (it satisfies the gap criterion `ArticleI.Sparse` and has infinitely many nonzero
coefficients, so `ArticleI.sparseRational` excludes rationality). Theorem A(1) for `{2,3}`
(`I4Base.pairIndependent`) then gives: for every `α ∈ K` with `0 < |α| < 1` in the complex
embedding, `f(α) = Σ_{a,b} α^{2^a 3^b}` (a convergent double sum) is transcendental
(`smooth_transcendental`), and in particular `f(2/3)` is (`smooth_two_thirds`).
-/

noncomputable section
namespace CandidateI.SmoothSeries

open ArticleI PowerSeries
open scoped Classical

/-- `n` is `3`-smooth: `n = 2^a 3^b`. -/
def Smooth (n : ℕ) : Prop := ∃ a b : ℕ, n = 2 ^ a * 3 ^ b

/-- The coefficients of `f`. -/
def c (n : ℕ) : K := if Smooth n then 1 else 0

/-- `f(z) = Σ_{a,b ≥ 0} z^{2^a 3^b}`. -/
def smoothSeries : Series := PowerSeries.mk c

theorem coeff_smooth (n : ℕ) : coeff n smoothSeries = c n := coeff_mk _ _

theorem smooth_ne_zero {n : ℕ} (h : Smooth n) : n ≠ 0 := by
  obtain ⟨a, b, rfl⟩ := h; positivity

theorem smooth_two (n : ℕ) : Smooth (2 * n) ↔ Smooth n := by
  constructor
  · rintro ⟨a, b, h⟩
    cases a with
    | zero =>
      exfalso
      have h2 : 2 ∣ 3 ^ b := ⟨n, by simpa using h.symm⟩
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
    | succ a =>
      exact ⟨a, b, by rw [pow_succ] at h; linarith⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a + 1, b, by ring⟩

theorem smooth_three (n : ℕ) : Smooth (3 * n) ↔ Smooth n := by
  constructor
  · rintro ⟨a, b, h⟩
    cases b with
    | zero =>
      exfalso
      have h3 : 3 ∣ 2 ^ a := ⟨n, by simpa using h.symm⟩
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      omega
    | succ b =>
      exact ⟨a, b, by rw [pow_succ] at h; linarith⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b + 1, by ring⟩

theorem smooth_eq_one {n : ℕ} (h : Smooth n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) : n = 1 := by
  obtain ⟨a, b, rfl⟩ := h
  cases a with
  | succ a => exact absurd (Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero a)) _) h2
  | zero =>
    cases b with
    | succ b => exact absurd (Dvd.dvd.mul_left (dvd_pow_self 3 (Nat.succ_ne_zero b)) _) h3
    | zero => rfl

/-- The coefficient identity of `f − V₃f − (V₂f − V₆f) = z`. -/
theorem key (n : ℕ) :
    c n - (if 3 ∣ n then c (n / 3) else 0) -
      ((if 2 ∣ n then c (n / 2) else 0) - (if 6 ∣ n then c (n / 6) else 0)) =
      if n = 1 then 1 else 0 := by
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ : 6 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
    have d3 : 6 * k / 3 = 2 * k := by omega
    have d2 : 6 * k / 2 = 3 * k := by omega
    have d6 : 6 * k / 6 = k := by omega
    have s6 : Smooth (6 * k) ↔ Smooth k := by
      rw [show 6 * k = 2 * (3 * k) by ring, smooth_two, smooth_three]
    have n1 : 6 * k ≠ 1 := by omega
    simp only [h2, h3, dvd_mul_right, ite_true, d3, d2, d6, n1, ite_false, c, s6, smooth_two,
      smooth_three]
    ring
  · obtain ⟨m, rfl⟩ := h2
    have h6 : ¬ 6 ∣ 2 * m := fun h => h3 (dvd_trans (by norm_num) h)
    have d2 : 2 * m / 2 = m := by omega
    have n1 : 2 * m ≠ 1 := by omega
    simp only [h3, h6, dvd_mul_right, ite_true, ite_false, d2, n1, c, smooth_two]
    ring
  · obtain ⟨m, rfl⟩ := h3
    have h6 : ¬ 6 ∣ 3 * m := fun h => h2 (dvd_trans (by norm_num) h)
    have d3 : 3 * m / 3 = m := by omega
    have n1 : 3 * m ≠ 1 := by omega
    simp only [h2, h6, dvd_mul_right, ite_true, ite_false, d3, n1, c, smooth_three]
    ring
  · have h6 : ¬ 6 ∣ n := fun h => h2 (dvd_trans (by norm_num) h)
    simp only [h2, h3, h6, ite_false, sub_zero, c]
    by_cases hs : Smooth n
    · rw [ite_eq_left hs, ite_eq_left (smooth_eq_one hs h2 h3)]
    · have : n ≠ 1 := fun e => hs ⟨0, 0, by simp [e]⟩
      rw [ite_eq_right hs, ite_eq_right this]

/-- The equation: `f − V₃f − (V₂f − V₆f) = X`. -/
theorem smoothSeries_eq :
    smoothSeries - V 3 smoothSeries - (V 2 smoothSeries - V 6 smoothSeries) = PowerSeries.X := by
  ext n
  simp only [map_sub, V, coeff_mk, coeff_X, coeff_smooth]
  rw [key n]

theorem smoothSeries_zero : constantCoeff smoothSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_smooth, c, ite_eq_right]
  exact fun h => smooth_ne_zero h rfl

/-- The operator `(1 − X₂)(1 − X₃)` over the alphabet `{2,3}`. -/
def op : MvPolynomial pair K :=
  (1 - MvPolynomial.X (⟨2, by simp [pair]⟩ : ↥pair)) *
    (1 - MvPolynomial.X (⟨3, by simp [pair]⟩ : ↥pair))

theorem op_ne : op ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.aeval (fun _ : ↥pair => (0 : K))) h
  simp [op] at e

theorem op_action :
    applyOp pair op smoothSeries = PowerSeries.X := by
  rw [op, opMul primePair _ _ smoothSeries_zero, opSub, opSub, opOne, opOne, opVar, opVar]
  have e : V 2 (smoothSeries - V 3 smoothSeries) = V 2 smoothSeries - V 6 smoothSeries := by
    rw [Vexpand (by norm_num), map_sub, ← Vexpand, ← Vexpand, Vcompose (by norm_num) (by norm_num)]
  simp only
  rw [e]
  exact smoothSeries_eq

/-- `f` is a solution over `{2,3}` with right-hand side `z`. -/
theorem smoothSeries_solution : SolutionOn pair smoothSeries := by
  refine ⟨primePair, smoothSeries_zero, op, op_ne, ?_⟩
  rw [op_action]
  refine ⟨?_, Polynomial.X, 1, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_X]; simp
  · simp [Represents]
  · intro w hw; simp at hw

/-- `f` satisfies the gap criterion. -/
theorem smoothSeries_sparse : Sparse smoothSeries := by
  intro n _ u hu h2 h3 hun
  rw [coeff_smooth, c, ite_eq_right]
  rintro ⟨a, b, rfl⟩
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have hqn : q ∣ 2 ^ a * 3 ^ b := dvd_trans hqu hun
  rcases (Nat.Prime.dvd_mul hq).mp hqn with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
    have := Nat.Coprime.coprime_dvd_left hqu h2
    rw [e] at this; norm_num at this
  · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
    have := Nat.Coprime.coprime_dvd_left hqu h3
    rw [e] at this; norm_num at this

/-- `f` is not rational. -/
theorem smoothSeries_not_rational : smoothSeries ∉ rational := by
  intro hr
  obtain ⟨T, hT⟩ := sparseRational smoothSeries_sparse hr
  have h := hT (2 ^ T) (Nat.lt_two_pow_self)
  rw [coeff_smooth, c, ite_eq_left ⟨T, 0, by simp⟩] at h
  exact one_ne_zero h

/-- The double sum `Σ_{a,b} z^{2^a 3^b}` is the power series sum. -/
theorem hasSum_double {z y : ℂ} :
    HasSum (term smoothSeries z) y ↔ HasSum (fun ab : ℕ × ℕ => z ^ (2 ^ ab.1 * 3 ^ ab.2)) y := by
  let e : ℕ × ℕ → ℕ := fun ab => 2 ^ ab.1 * 3 ^ ab.2
  have f2 : ∀ a b : ℕ, (2 ^ a * 3 ^ b).factorization 2 = a := by
    intro a b
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  have f3 : ∀ a b : ℕ, (2 ^ a * 3 ^ b).factorization 3 = b := by
    intro a b
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  have inj : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h2 := congrArg (fun n => n.factorization 2) h
    have h3 := congrArg (fun n => n.factorization 3) h
    simp only [e, f2, f3] at h2 h3
    rw [h2, h3]
  have zero : ∀ n ∉ Set.range e, term smoothSeries z n = 0 := by
    intro n hn
    have : ¬ Smooth n := fun ⟨a, b, h⟩ => hn ⟨(a, b), h.symm⟩
    simp [term, coeff_smooth, c, this]
  have comp : term smoothSeries z ∘ e = fun ab : ℕ × ℕ => z ^ (2 ^ ab.1 * 3 ^ ab.2) := by
    funext ab
    have : Smooth (e ab) := ⟨ab.1, ab.2, rfl⟩
    simp [term, coeff_smooth, c, this, e]
  rw [← inj.hasSum_iff zero, comp]

/-- **`f(α)` is transcendental** for every `α ∈ K` with `0 < |α| < 1` in the complex embedding:
the double sum `Σ_{a,b} α^{2^a 3^b}` converges and its value is transcendental over `K`. -/
theorem smooth_transcendental {α : K} (hα : InDisc α) :
    ∃ y : ℂ, HasSum (fun ab : ℕ × ℕ => embed α ^ (2 ^ ab.1 * 3 ^ ab.2)) y ∧ Transcendental K y := by
  have hs : HasSum (term smoothSeries (embed α)) (∑' n, term smoothSeries (embed α) n) :=
    (converges smoothSeries_solution _ hα.2).of_norm.hasSum
  refine ⟨_, hasSum_double.mp hs, ?_⟩
  have lin : LinearIndependent K (cl ∘ ![smoothSeries]) := by
    rw [linearIndependent_unique_iff]
    intro h
    exact smoothSeries_not_rational ((Submodule.Quotient.mk_eq_zero rational).mp h)
  have ind := I4Base.pairIndependent α hα (Fin 1) ![smoothSeries]
    (fun i => by fin_cases i; exact smoothSeries_solution) lin
    ![∑' n, term smoothSeries (embed α) n] (fun i => by fin_cases i; exact hs)
  exact algebraicIndependent_unique_type_iff.mp ind

theorem embed_two_thirds : embed (2 / 3 : K) = (2 / 3 : ℂ) := by
  rw [map_div₀, map_ofNat, map_ofNat]

theorem inDisc_two_thirds : InDisc (2 / 3 : K) := by
  refine ⟨by norm_num, ?_⟩
  rw [embed_two_thirds]
  norm_num [Complex.norm_div]

/-- **`f(2/3) = Σ_{a,b ≥ 0} (2/3)^{2^a 3^b}` is transcendental** (over `K`, hence over `ℚ`). -/
theorem smooth_two_thirds :
    ∃ y : ℂ, HasSum (fun ab : ℕ × ℕ => (2 / 3 : ℂ) ^ (2 ^ ab.1 * 3 ^ ab.2)) y ∧
      Transcendental K y ∧ Transcendental ℚ y := by
  obtain ⟨y, hy, ht⟩ := smooth_transcendental inDisc_two_thirds
  rw [embed_two_thirds] at hy
  refine ⟨y, hy, ht, fun h => ht (h.tower_top K)⟩

end CandidateI.SmoothSeries
