import CandidateII.Joint.WorkedFunctions

/-!
# The worked example of the introduction of Article II: the determinant and the recovery of the missing value

Section 1, "Two paths to the same power" (labels `toc:proof`, `main:two`, `main:worked`). `F(0) = 0` and
`F(z) = z/(1-z) + (1+tz) F(z²) + (1+z) F(z⁶)`. With `a(z) = 1+tz`, `b(z) = 1+z` and `c(z) = a(z)b(z²) + b(z)a(z⁶)`:

* `worked_two_steps`: the two-step identity (`main:two`) for functions, its matrix form, and the recovery of `F(α¹²)` when `c(α) ≠ 0`.
* `worked_determinant`: `det M(α) = -c(α)`, `c(-1/2) = 7/4 - 79t/128`, the value `t = 224/79`, and the two contributions.
* `worked_recover`: at `-1/2` the two weights are not zero, their sum is, the zero of `c` is simple, and differentiation recovers
  `F(α¹²)`.
* `worked_functions_and_values`: `F, V_4 F, V_36 F` are algebraically independent over `K(z)` and the values at `-1/2` satisfy an
  affine relation, the specialization of (`main:two`).

Only the last one uses the commutative algebra of OpenAI's library.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Opening

open Matrix

/-- `a(z) = 1 + tz`. -/
def shortWeight {R : Type*} [CommRing R] (t z : R) : R := 1 + t * z

/-- `b(z) = 1 + z`. -/
def longWeight {R : Type*} [CommRing R] (z : R) : R := 1 + z

/-- `c(z) = a(z) b(z²) + b(z) a(z⁶)`, the weight of `F(z¹²)` after two steps. -/
def twoPaths {R : Type*} [CommRing R] (t z : R) : R :=
  shortWeight t z * longWeight (z ^ 2) + longWeight z * shortWeight t (z ^ 6)

/-- The linear part `M(α)` of `(F(α), F(α⁴), F(α³⁶))` in the coordinates `F(α⁴), F(α¹²), F(α³⁶)`. -/
def observationMatrix {R : Type*} [CommRing R] (t z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![shortWeight t z * shortWeight t (z ^ 2), twoPaths t z, longWeight z * longWeight (z ^ 6);
    1, 0, 0;
    0, 0, 1]

/-- The term `r(z)` of the two-step identity. -/
def twoStepInput (t z : ℂ) : ℂ :=
  z / (1 - z) + shortWeight t z * (z ^ 2 / (1 - z ^ 2)) + longWeight z * (z ^ 6 / (1 - z ^ 6))

/-- **Article II, Section 1, "Two paths to the same power"**: the determinant. For every `t` in a field of characteristic
zero, `det M(α) = -c(α)`, `c(-1/2) = 7/4 - (79/128) t`, and this vanishes exactly for `t = 224/79`. For `t = 224/79` the two
contributions to `c(-1/2)` are `-165/316` and `165/316`, and at `2/3` both are positive. Uses: none. Difference: none. -/
theorem worked_determinant {K : Type*} [Field K] [CharZero K] :
    (∀ t α : K, (observationMatrix t α).det = -twoPaths t α) ∧
    (∀ t : K, twoPaths t (-1 / 2) = 7 / 4 - 79 / 128 * t) ∧
    (∀ t : K, twoPaths t (-1 / 2) = 0 ↔ t = 224 / 79) ∧
    (shortWeight (224 / 79 : K) (-1 / 2) * longWeight ((-1 / 2 : K) ^ 2) = -165 / 316 ∧
      longWeight (-1 / 2 : K) * shortWeight (224 / 79 : K) ((-1 / 2) ^ 6) = 165 / 316) ∧
    (0 < shortWeight (224 / 79 : ℝ) (2 / 3) * longWeight ((2 / 3 : ℝ) ^ 2) ∧
      0 < longWeight (2 / 3 : ℝ) * shortWeight (224 / 79 : ℝ) ((2 / 3) ^ 6)) := by
  have val (t : K) : twoPaths t (-1 / 2) = 7 / 4 - 79 / 128 * t := by
    simp only [twoPaths, shortWeight, longWeight]
    ring
  refine ⟨fun t α => ?_, val, fun t => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [observationMatrix, Matrix.det_fin_three]
  · rw [val]
    constructor
    · intro h
      linear_combination (-128 / 79 : K) * h
    · rintro rfl
      norm_num
  all_goals
    simp only [shortWeight, longWeight]
    norm_num

section Functions
open Metric (ball)

variable {t : ℂ} {F : ℂ → ℂ}

/-- **Article II, Section 1**: the two-step identity (label `main:two`) for the values of the solution, the observations
`(F(α), F(α⁴), F(α³⁶))` as `(r(α), 0, 0) + M(α) (F(α⁴), F(α¹²), F(α³⁶))`, and, when `c(α) ≠ 0`, the value `F(α¹²)` recovered from
them. Uses: none. Difference: `t` is any complex number, and only the equation at `α, α², α⁶` is used. -/
theorem worked_two_steps
    (eqF : ∀ z, ‖z‖ < 1 → F z = z / (1 - z) + (1 + t * z) * F (z ^ 2) + (1 + z) * F (z ^ 6))
    {α : ℂ} (hα : ‖α‖ < 1) :
    F α = twoStepInput t α + shortWeight t α * shortWeight t (α ^ 2) * F (α ^ 4) +
        twoPaths t α * F (α ^ 12) + longWeight α * longWeight (α ^ 6) * F (α ^ 36) ∧
    ![F α, F (α ^ 4), F (α ^ 36)] = ![twoStepInput t α, 0, 0] +
        observationMatrix t α *ᵥ ![F (α ^ 4), F (α ^ 12), F (α ^ 36)] ∧
    (twoPaths t α ≠ 0 → F (α ^ 12) = (F α - twoStepInput t α -
        shortWeight t α * shortWeight t (α ^ 2) * F (α ^ 4) -
        longWeight α * longWeight (α ^ 6) * F (α ^ 36)) / twoPaths t α) := by
  have pw (n : ℕ) (hn : n ≠ 0) : ‖α ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hα hn
  have two : F α = twoStepInput t α + shortWeight t α * shortWeight t (α ^ 2) * F (α ^ 4) +
      twoPaths t α * F (α ^ 12) + longWeight α * longWeight (α ^ 6) * F (α ^ 36) := by
    have h0 := eqF α hα
    have h2 := eqF (α ^ 2) (pw 2 (by norm_num))
    have h6 := eqF (α ^ 6) (pw 6 (by norm_num))
    simp only [← pow_mul, Nat.reduceMul] at h2 h6
    rw [h0, h2, h6]
    simp only [twoStepInput, twoPaths, shortWeight, longWeight]
    ring
  refine ⟨two, ?_, fun hc => ?_⟩
  · funext i
    fin_cases i
    · simp [observationMatrix]
      linear_combination two
    · simp [observationMatrix]
    · simp [observationMatrix]
  · rw [eq_div_iff hc]
    linear_combination -two

/-- **Article II, Section 1**: the recovery at `-1/2` for `t = 224/79`. Neither of the two weights is zero, their sum `c(-1/2)`
is, and `c` has a simple zero there (`c'(-1/2) = 749/158`). Differentiating the two-step identity gives the missing value
`F(α¹²)` from `F(α), F(α⁴), F(α³⁶)` and the first derivatives there. Uses: none.
Difference: ordinary derivatives of the holomorphic solution; the form with `θ = z d/dz` and explicit numbers is
`II214.recover`. -/
theorem worked_recover (hol : DifferentiableOn ℂ F (ball 0 1))
    (eqF : ∀ z, ‖z‖ < 1 → F z = z / (1 - z) + (1 + 224 / 79 * z) * F (z ^ 2) + (1 + z) * F (z ^ 6)) :
    let t : ℂ := 224 / 79
    let α : ℂ := -1 / 2
    let P : ℂ → ℂ := fun z => shortWeight t z * shortWeight t (z ^ 2)
    let Q : ℂ → ℂ := fun z => longWeight z * longWeight (z ^ 6)
    shortWeight t α * longWeight (α ^ 2) ≠ 0 ∧ longWeight α * shortWeight t (α ^ 6) ≠ 0 ∧
    twoPaths t α = 0 ∧ deriv (twoPaths t) α = 749 / 158 ∧
    F (α ^ 12) = (deriv F α - deriv (twoStepInput t) α -
        (deriv P α * F (α ^ 4) + P α * (4 * α ^ 3 * deriv F (α ^ 4))) -
        (deriv Q α * F (α ^ 36) + Q α * (36 * α ^ 35 * deriv F (α ^ 36)))) / (749 / 158) := by
  intro t α P Q
  have hα : ‖α‖ < 1 := by norm_num [α]
  have pw (n : ℕ) (hn : n ≠ 0) : ‖α ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hα hn
  have dF {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt F (deriv F z) z :=
    (hol.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hz))).hasDerivAt
  have dpow (n : ℕ) (hn : n ≠ 0) :
      HasDerivAt (fun z => F (z ^ n)) (deriv F (α ^ n) * (n * α ^ (n - 1))) α :=
    (dF (pw n hn)).comp α (hasDerivAt_pow n α)
  have hc : HasDerivAt (twoPaths t) (749 / 158) α := by
    have e : twoPaths t = fun z => (1 + t * z) * (1 + z ^ 2) + (1 + z) * (1 + t * z ^ 6) := rfl
    have d1 : HasDerivAt (fun z : ℂ => 1 + t * z) (t * 1) α := ((hasDerivAt_id α).const_mul t).const_add 1
    have d2 : HasDerivAt (fun z : ℂ => 1 + z ^ 2) ((2 : ℕ) * α ^ (2 - 1)) α :=
      (hasDerivAt_pow 2 α).const_add 1
    have d3 : HasDerivAt (fun z : ℂ => 1 + z) 1 α := (hasDerivAt_id α).const_add 1
    have d4 : HasDerivAt (fun z : ℂ => 1 + t * z ^ 6) (t * ((6 : ℕ) * α ^ (6 - 1))) α :=
      ((hasDerivAt_pow 6 α).const_mul t).const_add 1
    rw [e]
    convert (d1.mul d2).add (d3.mul d4) using 1
    norm_num [t, α]
  have zero : twoPaths t α = 0 := by norm_num [twoPaths, shortWeight, longWeight, t, α]
  have dP : DifferentiableAt ℂ P α := by
    simp only [P, shortWeight]
    fun_prop
  have dQ : DifferentiableAt ℂ Q α := by
    simp only [Q, longWeight]
    fun_prop
  have ne (n : ℕ) (hn : n ≠ 0) : 1 - α ^ n ≠ 0 := by
    intro h
    have := pw n hn
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl _ this
  have dR : DifferentiableAt ℂ (twoStepInput t) α := by
    have h1 : 1 - α ≠ 0 := by simpa using ne 1 one_ne_zero
    have h2 := ne 2 two_ne_zero
    have h6 := ne 6 (by norm_num)
    have e : twoStepInput t = fun z => z / (1 - z) + (1 + t * z) * (z ^ 2 / (1 - z ^ 2)) +
      (1 + z) * (z ^ 6 / (1 - z ^ 6)) := rfl
    rw [e]
    fun_prop (disch := assumption)
  have near : F =ᶠ[nhds α] fun z => twoStepInput t z + P z * F (z ^ 4) + twoPaths t z * F (z ^ 12) +
      Q z * F (z ^ 36) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show α ∈ ball (0 : ℂ) 1 by simpa using hα)] with z hz
    exact (worked_two_steps eqF (by simpa using hz)).1
  have whole := ((dR.hasDerivAt.add (dP.hasDerivAt.mul (dpow 4 (by norm_num)))).add
    (hc.mul (dpow 12 (by norm_num)))).add (dQ.hasDerivAt.mul (dpow 36 (by norm_num)))
  have key := (near.deriv_eq).trans whole.deriv
  rw [zero, zero_mul, add_zero] at key
  refine ⟨?_, ?_, zero, hc.deriv, ?_⟩
  · norm_num [shortWeight, longWeight, t, α]
  · norm_num [shortWeight, longWeight, t, α]
  · rw [eq_div_iff (by norm_num)]
    push_cast at key
    linear_combination -key

end Functions

section Independence
open II178 (Eqn V)
open II185
open CandidateII.Bridge CandidateII.Joint.Worked
open Metric (ball)

/-- **Article II, Section 1, "Lifting after dilation"** (label `main:sec`, the worked example `main:worked`): the functions
`F, V_4 F, V_36 F` are algebraically independent over `ℂ(z)`, hence over `K(z)`, yet their values at `-1/2` satisfy an affine
relation, `Y_1 + (4455/6241) Y_2 - (65/128) Y_3 + 4625/9954`, which generates all relations. It is the two-step identity
(`main:two`), which also involves `F(z¹²)`, at `-1/2`: the coefficients of that identity there are the displayed numbers and `0`.
`f` is the Taylor series of the solution `F`. Uses: OpenAI library (through Theorem A.1).
Difference: the field of scalars `base` is `ℂ(z)`, which contains `K(z)`. -/
theorem worked_functions_and_values {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (eqF : ∀ z, ‖z‖ < 1 → F z = z / (1 - z) + (1 + 224 / 79 * z) * F (z ^ 2) + (1 + z) * F (z ^ 6)) :
    ∃ f : PowerSeries Qbar,
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => algebraMap Qbar ℂ (PowerSeries.coeff n f) * z ^ n) (F z)) ∧
      (let g := PowerSeries.map (algebraMap Qbar ℂ) f;
        AlgebraicIndependent base ![inc g, inc (PowerSeries.expand 4 (by decide) g),
          inc (PowerSeries.expand 36 (by decide) g)]) ∧
      (let α : ℂ := -1 / 2;
        RingHom.ker (MvPolynomial.aeval (R := Qbar) ![F α, F (α ^ 4), F (α ^ 36)]) =
          Ideal.span {MvPolynomial.X 0 + MvPolynomial.C (4455 / 6241 : Qbar) * MvPolynomial.X 1 -
            MvPolynomial.C (65 / 128 : Qbar) * MvPolynomial.X 2 + MvPolynomial.C (4625 / 9954 : Qbar)} ∧
        F α + 4455 / 6241 * F (α ^ 4) - 65 / 128 * F (α ^ 36) + 4625 / 9954 = 0 ∧
        twoStepInput (224 / 79) α = -4625 / 9954 ∧
        shortWeight (224 / 79) α * shortWeight (224 / 79) (α ^ 2) = -4455 / 6241 ∧
        twoPaths (224 / 79) α = 0 ∧ longWeight α * longWeight (α ^ 6) = 65 / 128) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j⟩ := Mixed.exists_embedding (K := Qbar) 3
  obtain ⟨f, hf⟩ : ∃ f : PowerSeries Qbar, Eqn f := by
    have h := (II177.unique II178.coupled () () (II178.node Qbar) (le_refl 2) rfl rfl rfl).exists
    rwa [II178.short, II178.long] at h
  have hd : Disc f := by
    refine disc_of_data II178.coupled (le_refl 2) () () (II178.node Qbar) rfl rfl rfl ?_
    rw [II178.short, II178.long]
    exact hf
  have same := eqOn_fn hf hd hF hF0 (fun z hz => by
    rw [eqF z hz]
    simp [map_ofNat]
    ring)
  have e1 : algebraMap Qbar ℂ (-1 / 2) = -1 / 2 := by simp [map_ofNat]
  have val (n : ℕ) (hn : n ≠ 0) : V f ((-1 / 2 : Qbar) ^ n) = F ((-1 / 2 : ℂ) ^ n) := by
    have h : ‖(-1 / 2 : ℂ) ^ n‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by norm_num) hn
    rw [same (by simpa using h), V, value_eq_fn, pow_one, map_pow, e1]
    rfl
  have v1 : V f (-1 / 2 : Qbar) = F (-1 / 2 : ℂ) := by
    have h := val 1 one_ne_zero
    rwa [pow_one, pow_one] at h
  have consts : twoStepInput (224 / 79) (-1 / 2) = -4625 / 9954 ∧
      shortWeight (224 / 79 : ℂ) (-1 / 2) * shortWeight (224 / 79) ((-1 / 2) ^ 2) = -4455 / 6241 ∧
      twoPaths (224 / 79 : ℂ) (-1 / 2) = 0 ∧
      longWeight (-1 / 2 : ℂ) * longWeight ((-1 / 2) ^ 6) = 65 / 128 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [twoStepInput, twoPaths, shortWeight, longWeight]
  refine ⟨f, fun z hz => ?_, functions_independent (C := AlgebraicClosure (ZMod 3)) j f hf, ?_, ?_,
    consts⟩
  · rw [same (by simpa using hz)]
    exact (hd z hz).of_norm.hasSum
  · have ideal := II178.printedIdeal204 (C := AlgebraicClosure (ZMod 3)) j f hf
    simp only [v1, val 4 (by decide), val 36 (by decide)] at ideal
    rw [ideal]
    congr 2
    simp only [neg_div, map_neg]
    ring
  · have two := (worked_two_steps eqF (α := -1 / 2) (by norm_num)).1
    rw [consts.1, consts.2.1, consts.2.2.1, consts.2.2.2] at two
    linear_combination two

end Independence

end CandidateII.Opening
end
