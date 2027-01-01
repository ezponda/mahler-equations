import CandidateII.Principal

/-!
# The two sentences on the size of the bound in Theorem A.1 (Article II, `mult:estimate`)

Theorem A.1 bounds `ord_x P(x,y(x))` by `D (n B_n)^{2n²}`, where `n = t+1`, `c = 8n²`, `L = qΔ^n`,
`K_* = 2 n! c^{n(n+1)}`, `C₀ = D L² K_*²`, `B_r = C₀^{r²}`. The statement continues:

* "For fixed dimension this bound is polynomial in `D, q, Δ`." Here `orderBound_eq`: the bound is the monomial
  `orderConstant n · D^{2n⁴+1} q^{4n⁴} Δ^{4n⁵}`, and `polynomial_bound` states the estimate in this form, with one
  polynomial in three variables for each dimension, valid over all fields and all systems.
* "For fixed `q` this is `O(N^7)` when `t = O(N)`, `log D = O(N)` and `log Δ = O(N²)`." Here `log_bound_seventh`,
  with a constant that depends only on `q` and on the constant in the three hypotheses, and
  `log_order_isBigO`, the same for sequences.

The hypotheses of Theorem A.1 on the system are collected in `IsSystem`; they are those of
`Principal.theorem_A_1`, clause by clause.
-/

set_option autoImplicit false

open MvPolynomial Filter Asymptotics

noncomputable section
namespace CandidateII.Local

universe u

/-- The hypotheses of Theorem A.1 on `q ≥ 2`, the field, `t ≥ 1`, `Δ ≥ 2` and the tuple `y`: `q ≠ 0` in the
algebraically closed field `E`; `x, y_1, …, y_t` are algebraically independent over `E`; and there are a polynomial
`d₀(x)` with `d₀(0) ≠ 0` and polynomials `Ψ_i(x,Y)` such that `d₀`, `x d₀` and all `Ψ_i` have total degree at most
`Δ`, `d₀(x) y_i(x) = Ψ_i(x, y(x^q))`, and `Y_i ↦ Ψ_i/d₀` is a finite endomorphism of `E(x)[Y_1, …, Y_t]`. -/
structure IsSystem (E : Type u) [Field E] [IsAlgClosed E] (q t Δ : ℕ) (hq : 2 ≤ q) (y : Fin t → PowerSeries E) :
    Prop where
  char : (q : E) ≠ 0
  dim : 1 ≤ t
  two_le : 2 ≤ Δ
  indep : AlgebraicIndependent E (fun i : Option (Fin t) => i.elim PowerSeries.X y)
  equation : ∃ (d₀ : Polynomial E) (Ψ : Fin t → MvPolynomial (Option (Fin t)) E),
    d₀.coeff 0 ≠ 0 ∧ d₀.natDegree ≤ Δ ∧ (Polynomial.X * d₀).natDegree ≤ Δ ∧ (∀ i, (Ψ i).totalDegree ≤ Δ) ∧
    (∀ i, algebraMap (Polynomial E) (PowerSeries E) d₀ * y i =
      aeval (fun k : Option (Fin t) => k.elim PowerSeries.X
        (fun l => PowerSeries.expand q (by omega) (y l))) (Ψ i)) ∧
    (aeval (R := RatFunc E) (fun i : Fin t =>
      (C ((algebraMap (Polynomial E) (RatFunc E) d₀)⁻¹) *
        aeval (fun k : Option (Fin t) => k.elim (C RatFunc.X) X) (Ψ i) :
          MvPolynomial (Fin t) (RatFunc E)))).toRingHom.Finite

/-- The order at zero of `P(x, y(x))`. -/
def arcOrder {E : Type u} [Field E] {t : ℕ} (y : Fin t → PowerSeries E) (P : MvPolynomial (Option (Fin t)) E) :
    ℕ∞ := (aeval (fun k : Option (Fin t) => k.elim PowerSeries.X y) P).order

/-- The explicit bound (A.1), `D (n B_n)^{2n²}`. -/
def orderBound (t D q Δ : ℕ) : ℕ :=
  let n := t + 1
  let c := 8 * n ^ 2
  let L := q * Δ ^ n
  let K := 2 * n.factorial * c ^ (n * (n + 1))
  let C₀ := D * L ^ 2 * K ^ 2
  let B : ℕ → ℕ := fun r => C₀ ^ (r ^ 2)
  D * (n * B n) ^ (2 * n ^ 2)

/-- The factor of (A.1) that depends only on `n = t + 1`: `n^{2n²} K_*^{4n⁴}`. -/
def orderConstant (n : ℕ) : ℕ :=
  n ^ (2 * n ^ 2) * (2 * n.factorial * (8 * n ^ 2) ^ (n * (n + 1))) ^ (4 * n ^ 4)

/-- For fixed dimension the bound (A.1) is a monomial in `D, q, Δ`. -/
theorem orderBound_eq (t D q Δ : ℕ) : orderBound t D q Δ =
    orderConstant (t + 1) * D ^ (2 * (t + 1) ^ 4 + 1) * q ^ (4 * (t + 1) ^ 4) * Δ ^ (4 * (t + 1) ^ 5) := by
  simp only [orderBound, orderConstant]
  generalize 2 * (t + 1).factorial * (8 * (t + 1) ^ 2) ^ ((t + 1) * (t + 1 + 1)) = K
  generalize t + 1 = n
  simp only [mul_pow, ← pow_mul]
  ring

/-- The bound (A.1) for a system in the sense of `IsSystem`. Uses: OpenAI library. -/
theorem order_le {E : Type u} [Field E] [IsAlgClosed E] {q t D Δ : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D)
    {y : Fin t → PowerSeries E} (sys : IsSystem E q t Δ hq y) (P : MvPolynomial (Option (Fin t)) E) (hP : P ≠ 0)
    (deg_P : P.totalDegree ≤ D) : arcOrder y P ≤ (orderBound t D q Δ : ℕ) := by
  obtain ⟨d₀, Ψ, h0, h1, h2, h3, h4, h5⟩ := sys.equation
  exact Principal.theorem_A_1 hq sys.char sys.dim hD sys.two_le y sys.indep d₀ Ψ h0 h1 h2 h3 h4 h5 P hP deg_P

/-- **Theorem A.1, first remark: for fixed dimension the bound is polynomial in `D, q, Δ`.** For each `t` there is
one polynomial `p` in three variables with nonnegative integer coefficients (in fact a monomial) such that
`ord_x P(x,y(x)) ≤ p(D, q, Δ)` for every field, every `q`, `D`, `Δ` and every system of dimension `t`; and `p` is the
bound (A.1).

Uses: OpenAI library. -/
theorem polynomial_bound (t : ℕ) : ∃ p : MvPolynomial (Fin 3) ℕ,
    (∀ D q Δ : ℕ, MvPolynomial.eval ![D, q, Δ] p = orderBound t D q Δ) ∧
    ∀ (E : Type u) [Field E] [IsAlgClosed E] (q D Δ : ℕ) (hq : 2 ≤ q) (_ : 2 ≤ D) (y : Fin t → PowerSeries E)
      (_ : IsSystem E q t Δ hq y) (P : MvPolynomial (Option (Fin t)) E) (_ : P ≠ 0) (_ : P.totalDegree ≤ D),
      arcOrder y P ≤ (MvPolynomial.eval ![D, q, Δ] p : ℕ) := by
  let p : MvPolynomial (Fin 3) ℕ := C (orderConstant (t + 1)) * X 0 ^ (2 * (t + 1) ^ 4 + 1) *
    X 1 ^ (4 * (t + 1) ^ 4) * X 2 ^ (4 * (t + 1) ^ 5)
  have hp : ∀ D q Δ : ℕ, MvPolynomial.eval ![D, q, Δ] p = orderBound t D q Δ := by
    intro D q Δ
    rw [orderBound_eq]
    simp [p]
  refine ⟨p, hp, fun E _ _ q D Δ hq hD y sys P hP deg_P => ?_⟩
  rw [hp]
  exact order_le hq hD sys P hP deg_P

/-- **Theorem A.1, second remark: for fixed `q` the logarithmic bound is `O(N^7)` when `t = O(N)`,
`log D = O(N)` and `log Δ = O(N²)`.** For every `q ≥ 2` and every constant `A` there is a constant `K` such that, for
all `N ≥ 1`, all `t ≤ A N`, `log D ≤ A N`, `log Δ ≤ A N²`, every field and every system,
`log(2 + ord_x P(x,y(x))) ≤ K N^7`. The order is finite by `order_le`.

Uses: OpenAI library. -/
theorem log_bound_seventh (q : ℕ) (hq : 2 ≤ q) (A : ℝ) : ∃ K : ℝ,
    ∀ (E : Type u) [Field E] [IsAlgClosed E] (N t D Δ : ℕ) (_ : 1 ≤ N) (_ : (t : ℝ) ≤ A * N)
      (_ : 2 ≤ D) (_ : Real.log D ≤ A * N) (_ : Real.log Δ ≤ A * (N : ℝ) ^ 2) (y : Fin t → PowerSeries E)
      (_ : IsSystem E q t Δ hq y) (P : MvPolynomial (Option (Fin t)) E) (_ : P ≠ 0) (_ : P.totalDegree ≤ D),
      Real.log (2 + ((arcOrder y P).toNat : ℝ)) ≤ K * (N : ℝ) ^ 7 := by
  obtain ⟨K₀, h⟩ := Principal.theorem_A_1_logarithmic.{u}
  set a : ℝ := |A| + 1 with ha
  have a1 : 1 ≤ a := by linarith [abs_nonneg A]
  have lq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  refine ⟨|K₀| * a ^ 4 * (a + Real.log q + a * a + a ^ 2 * (2 * a)), ?_⟩
  intro E _ _ N t D Δ hN ht hD lD lΔ y sys P hP deg_P
  obtain ⟨d₀, Ψ, h0, h1, h2, h3, h4, h5⟩ := sys.equation
  have key := h E q t D Δ hq sys.char sys.dim hD sys.two_le y sys.indep d₀ Ψ h0 h1 h2 h3 h4 h5 P hP deg_P
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0 : ℝ) ≤ N := by linarith
  have Aa : A ≤ a := by linarith [le_abs_self A]
  set n : ℝ := ((t + 1 : ℕ) : ℝ) with hn
  have n1 : 1 ≤ n := by
    rw [hn]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have nle : n ≤ a * N := by
    rw [hn]
    push_cast
    have : A * N ≤ |A| * N := mul_le_mul_of_nonneg_right (le_abs_self A) N0
    rw [ha, add_mul, one_mul]
    linarith
  have dD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have dΔ : 0 ≤ Real.log Δ := Real.log_natCast_nonneg Δ
  have ln0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have ln1 : Real.log (2 * n) ≤ 2 * a * N := by
    refine (Real.log_le_self (by linarith)).trans ?_
    rw [mul_assoc]
    linarith
  have N3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ N1
  have NN : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ N1 (by norm_num)
  have b1 : Real.log D ≤ a * (N : ℝ) ^ 3 :=
    lD.trans ((mul_le_mul_of_nonneg_right Aa N0).trans (mul_le_mul_of_nonneg_left NN (by linarith)))
  have b2 : Real.log q ≤ Real.log q * (N : ℝ) ^ 3 := le_mul_of_one_le_right lq N3
  have b3 : n * Real.log Δ ≤ a * a * (N : ℝ) ^ 3 := by
    have : Real.log Δ ≤ a * (N : ℝ) ^ 2 := lΔ.trans (mul_le_mul_of_nonneg_right Aa (by positivity))
    calc n * Real.log Δ ≤ (a * N) * (a * (N : ℝ) ^ 2) := by gcongr
      _ = a * a * (N : ℝ) ^ 3 := by ring
  have b4 : n ^ 2 * Real.log (2 * n) ≤ a ^ 2 * (2 * a) * (N : ℝ) ^ 3 := by
    calc n ^ 2 * Real.log (2 * n) ≤ (a * N) ^ 2 * (2 * a * N) := by gcongr
      _ = a ^ 2 * (2 * a) * (N : ℝ) ^ 3 := by ring
  have total : Real.log D + Real.log q + n * Real.log Δ + n ^ 2 * Real.log (2 * n) ≤
      (a + Real.log q + a * a + a ^ 2 * (2 * a)) * (N : ℝ) ^ 3 := by
    rw [add_mul, add_mul, add_mul]
    linarith
  have pos : 0 ≤ Real.log D + Real.log q + n * Real.log Δ + n ^ 2 * Real.log (2 * n) := by positivity
  refine key.trans ?_
  calc K₀ * n ^ 4 * (Real.log D + Real.log q + n * Real.log Δ + n ^ 2 * Real.log (2 * n))
      ≤ |K₀| * (a * N) ^ 4 * ((a + Real.log q + a * a + a ^ 2 * (2 * a)) * (N : ℝ) ^ 3) := by
        have := le_abs_self K₀
        gcongr
    _ = |K₀| * a ^ 4 * (a + Real.log q + a * a + a ^ 2 * (2 * a)) * (N : ℝ) ^ 7 := by ring

/-- The second remark for sequences: `q` is fixed, and for each `N` there are a system of dimension `t N` over a
field `E N` and a nonzero polynomial `P N` of degree at most `D N`. If `t = O(N)`, `log D = O(N)` and `log Δ = O(N²)`,
then `log(2 + ord_x P(x,y(x))) = O(N^7)`.

Uses: OpenAI library. -/
theorem log_order_isBigO (q : ℕ) (hq : 2 ≤ q) (E : ℕ → Type u) [∀ N, Field (E N)] [∀ N, IsAlgClosed (E N)]
    (t D Δ : ℕ → ℕ) (hD : ∀ N, 2 ≤ D N) (y : ∀ N, Fin (t N) → PowerSeries (E N))
    (sys : ∀ N, IsSystem (E N) q (t N) (Δ N) hq (y N)) (P : ∀ N, MvPolynomial (Option (Fin (t N))) (E N))
    (hP : ∀ N, P N ≠ 0) (deg_P : ∀ N, (P N).totalDegree ≤ D N)
    (ht : (fun N => (t N : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ))
    (lD : (fun N => Real.log (D N)) =O[atTop] fun N : ℕ => (N : ℝ))
    (lΔ : (fun N => Real.log (Δ N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ 2) :
    (fun N => Real.log (2 + ((arcOrder (y N) (P N)).toNat : ℝ))) =O[atTop] fun N : ℕ => (N : ℝ) ^ 7 := by
  obtain ⟨c₁, h₁⟩ := ht.bound
  obtain ⟨c₂, h₂⟩ := lD.bound
  obtain ⟨c₃, h₃⟩ := lΔ.bound
  obtain ⟨K, hK⟩ := log_bound_seventh.{u} q hq (max c₁ (max c₂ c₃))
  refine IsBigO.of_bound K ?_
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop 1] with N e₁ e₂ e₃ hN
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have pos : 0 ≤ Real.log (2 + ((arcOrder (y N) (P N)).toNat : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (arcOrder (y N) (P N)).toNat])
  rw [Real.norm_of_nonneg pos, Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_of_nonneg N0] at e₁ e₂
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)] at e₃
  refine hK (E N) N (t N) (D N) (Δ N) hN ?_ (hD N) ?_ ?_ (y N) (sys N) (P N) (hP N) (deg_P N)
  · exact ((le_abs_self _).trans e₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) N0)
  · exact ((le_abs_self _).trans e₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) N0)
  · exact ((le_abs_self _).trans e₃).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

end CandidateII.Local
