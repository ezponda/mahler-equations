import ArticleOne.I4BaseCoeffExtension
import ArticleOne.I4ContactoValues
import ArticleOne.I4DescensoRotationClass
import CandidateI.MovedPointsRoots
import CandidateI.Orbits.Cocycles
import Mathlib.RingTheory.Localization.NumDen

/-!
# Lambert series with weights on powers of two

For weights `ω : ℕ → K` the series `lambert ω = ∑_s ω(s) Θ_{0,1}(z^s)` has the coefficient `∑_{s ∣ n} ω(s)` at
`z^n`, `n ≥ 1`. If `ω` is supported on the powers of two and `ξ` has 2-power order, `F(ξz) - F(z)` is
rational, since only the terms with `s < 2^m` change.

* `rotate_sub_mem`: this statement.
* `fixed_constant`: a Laurent series fixed by all rotations of 2-power order is constant.
* `exists_combination`: if finitely many such series are algebraically dependent over `K(z)`, a nontrivial
  combination of them over `K` is a rational function.
* `rational_value`: a power series that is a rational function takes at a contracting point of `K` a value
  in `K`; an apparent pole is removed by reducing the fraction.
-/

set_option autoImplicit false
open ArticleI Finset PowerSeries I4Contacto
open scoped Classical

namespace CandidateI.Orbits.Dyadic
noncomputable section

/-- `∑_s ω(s) Θ_{0,1}(z^s)`, where `Θ_{0,1}(z) = ∑_{t ≥ 1} z^t`. -/
def lambert (ω : ℕ → K) : Series := PowerSeries.mk fun n => ∑ s ∈ n.divisors, ω s

theorem coeff_lambert (ω : ℕ → K) (n : ℕ) : coeff n (lambert ω) = ∑ s ∈ n.divisors, ω s := coeff_mk _ _

/-- `1/(1 - z^s)`. -/
def geometric (s : ℕ) : Series := PowerSeries.mk fun n => if s ∣ n then 1 else 0

theorem geometric_rational {s : ℕ} (hs : 0 < s) : geometric s ∈ I4Descenso.Rotation.rational K := by
  refine ⟨1, 1 - Polynomial.X ^ s, by simp [hs.ne'], ?_⟩
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', geometric, coeff_mk, coeff_mk,
    PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hs.ne']
  · by_cases h : s ≤ n
    · simp [h, hn.ne', Nat.dvd_sub_iff_left h (dvd_refl s)]
    · have nd : ¬ s ∣ n := fun d => h (Nat.le_of_dvd hn d)
      simp [h, hn.ne', nd]

/-- **Rotations.** For weights on powers of two and `ξ^(2^m) = 1`, `F(ξz) - F(z)` is rational. -/
theorem rotate_sub_mem {ω : ℕ → K} (supp : ∀ s, ω s ≠ 0 → ∃ e, s = 2 ^ e) {ξ : K} {m : ℕ}
    (hξ : ξ ^ 2 ^ m = 1) : rescale ξ (lambert ω) - lambert ω ∈ I4Descenso.Rotation.rational K := by
  let G : Series := ∑ s ∈ Finset.Ico 1 (2 ^ m), ω s • geometric s
  have hG : G ∈ I4Descenso.Rotation.rational K := Submodule.sum_mem _ fun s hs =>
    Submodule.smul_mem _ _ (geometric_rational (Finset.mem_Ico.mp hs).1)
  have e : rescale ξ (lambert ω) - lambert ω = rescale ξ G - G := by
    ext n
    rw [map_sub, map_sub, coeff_rescale, coeff_rescale, coeff_lambert]
    have hc : coeff n G = ∑ s ∈ (Finset.Ico 1 (2 ^ m)).filter (· ∣ n), ω s := by
      simp only [G, map_sum, map_smul, geometric, coeff_mk, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_filter]
    rw [hc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    by_cases trivial : ξ ^ n = 1
    · rw [trivial, one_mul, one_mul, sub_self, sub_self]
    · have sums : ∑ s ∈ n.divisors, ω s = ∑ s ∈ (Finset.Ico 1 (2 ^ m)).filter (· ∣ n), ω s := by
        symm
        refine Finset.sum_subset (fun s hs => ?_) fun s hs out => ?_
        · exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hs).2, hn.ne'⟩
        · by_contra ne
          obtain ⟨f, rfl⟩ := supp s ne
          have d := (Nat.mem_divisors.mp hs).1
          refine out (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_two_pow, ?_⟩, d⟩)
          by_contra! le
          have mf : m ≤ f := (Nat.pow_le_pow_iff_right one_lt_two).mp le
          obtain ⟨c, hc⟩ := (pow_dvd_pow 2 mf).trans d
          exact trivial (by rw [hc, pow_mul, hξ, one_pow])
      rw [sums]
  rw [e]
  exact Submodule.sub_mem _ (I4Descenso.Rotation.rescaleRational ξ hG) hG

/-! ### Rotations of Laurent series -/

/-- The field `K(z)`. -/
abbrev Rational := FractionRing (Polynomial K)

/-- The embedding of `K(z)` in the field of Laurent series. -/
local instance laurentAlgebra : Algebra Rational (LaurentSeries K) :=
  I4Base.CoeffExtension.rationalLaurent.toAlgebra

theorem embed_polynomial (N : Polynomial K) :
    algebraMap Rational (LaurentSeries K) (algebraMap (Polynomial K) Rational N) =
      HahnSeries.ofPowerSeries ℤ K (N : Series) :=
  IsFractionRing.lift_algebraMap I4Base.CoeffExtension.polynomialLaurent_injective N

/-- The roots of unity of 2-power order. -/
def Roots := {ξ : K // ∃ m : ℕ, ξ ^ 2 ^ m = 1}

theorem Roots.ne_zero (ξ : Roots) : ξ.1 ≠ 0 := by
  obtain ⟨m, hm⟩ := ξ.2
  intro h
  rw [h, zero_pow (pow_pos two_pos m).ne'] at hm
  exact zero_ne_one hm

theorem rescale_ofPowerSeries_injective (ξ : Roots) :
    Function.Injective ((HahnSeries.ofPowerSeries ℤ K).comp (rescale ξ.1)) :=
  HahnSeries.ofPowerSeries_injective.comp (rescale_injective ξ.ne_zero)

/-- `z ↦ ξz` on Laurent series. -/
def turn (ξ : Roots) : LaurentSeries K →+* LaurentSeries K :=
  IsFractionRing.lift (A := Series) (rescale_ofPowerSeries_injective ξ)

theorem turn_ofPowerSeries (ξ : Roots) (f : Series) :
    turn ξ (HahnSeries.ofPowerSeries ℤ K f) = HahnSeries.ofPowerSeries ℤ K (rescale ξ.1 f) :=
  IsFractionRing.lift_algebraMap (rescale_ofPowerSeries_injective ξ) f

theorem comp_injective (ξ : Roots) : Function.Injective
    ((algebraMap (Polynomial K) Rational).comp
      (Polynomial.compRingHom (Polynomial.C ξ.1 * Polynomial.X))) := by
  refine (IsFractionRing.injective (Polynomial K) Rational).comp fun N M h => ?_
  have h' : N.comp (Polynomial.C ξ.1 * Polynomial.X) = M.comp (Polynomial.C ξ.1 * Polynomial.X) := h
  apply Polynomial.coe_injective K
  apply rescale_injective ξ.ne_zero
  rw [I4Descenso.Rotation.rescalePolynomial, I4Descenso.Rotation.rescalePolynomial, h']

/-- `z ↦ ξz` on rational functions. -/
def turnRational (ξ : Roots) : Rational →+* Rational := IsFractionRing.lift (comp_injective ξ)

theorem turn_algebraMap (ξ : Roots) (x : Rational) :
    turn ξ (algebraMap Rational (LaurentSeries K) x) =
      algebraMap Rational (LaurentSeries K) (turnRational ξ x) := by
  have e : (turn ξ).comp (algebraMap Rational (LaurentSeries K)) =
      (algebraMap Rational (LaurentSeries K)).comp (turnRational ξ) := by
    apply IsLocalization.ringHom_ext (M := nonZeroDivisors (Polynomial K))
    refine RingHom.ext fun N => ?_
    change turn ξ (algebraMap Rational (LaurentSeries K) (algebraMap (Polynomial K) Rational N)) =
      algebraMap Rational (LaurentSeries K) (turnRational ξ (algebraMap (Polynomial K) Rational N))
    have h : turnRational ξ (algebraMap (Polynomial K) Rational N) =
        algebraMap (Polynomial K) Rational (N.comp (Polynomial.C ξ.1 * Polynomial.X)) :=
      IsFractionRing.lift_algebraMap (comp_injective ξ) N
    rw [h, embed_polynomial, embed_polynomial, turn_ofPowerSeries, I4Descenso.Rotation.rescalePolynomial]
  exact DFunLike.congr_fun e x

/-- A Laurent series fixed by all rotations of 2-power order is constant. -/
theorem fixed_constant (x : LaurentSeries K) (h : ∀ ξ, turn ξ x = x) :
    ∃ a : K, algebraMap Rational (LaurentSeries K) (algebraMap K Rational a) = x := by
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : Series)) x
  have hp' : x * HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ n) = HahnSeries.ofPowerSeries ℤ K p := hp
  have scale (ξ : Roots) : rescale ξ.1 p = PowerSeries.C (ξ.1 ^ n) * p := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← turn_ofPowerSeries, ← hp', map_mul, h, turn_ofPowerSeries, map_pow, rescale_X, mul_pow, ← map_pow,
      map_mul, map_mul, ← hp']
    ring
  have zero (m : ℕ) (hm : m ≠ n) : coeff m p = 0 := by
    by_contra ne
    obtain ⟨ζ, hζ⟩ := MovedPoints.exists_primitive (pow_pos two_pos (m + n) : 0 < 2 ^ (m + n))
    have e := congrArg (coeff m) (scale ⟨ζ, m + n, hζ.pow_eq_one⟩)
    rw [coeff_rescale, coeff_C_mul] at e
    have big : m + n < 2 ^ (m + n) := Nat.lt_two_pow_self
    exact hm (hζ.pow_inj (by omega) (by omega) (mul_right_cancel₀ ne e))
  have shape : p = PowerSeries.C (coeff n p) * PowerSeries.X ^ n := by
    ext m
    rw [coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with e
    · rw [e, mul_one]
    · rw [mul_zero, zero m e]
  refine ⟨coeff n p, ?_⟩
  have nz : HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ n) ≠ 0 := fun z =>
    pow_ne_zero n PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (z.trans (map_zero _).symm))
  apply mul_right_cancel₀ nz
  rw [hp', IsScalarTower.algebraMap_apply K (Polynomial K) Rational, embed_polynomial]
  conv_rhs => rw [shape, map_mul]
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coe_C]

/-- A power series in the class of rational functions comes from `K(z)`. -/
theorem exists_fraction {f : Series} (hf : f ∈ I4Descenso.Rotation.rational K) :
    ∃ v : Rational, algebraMap Rational (LaurentSeries K) v = HahnSeries.ofPowerSeries ℤ K f := by
  obtain ⟨N, D, hD, eq⟩ := hf
  have nz : D ≠ 0 := fun h => hD (by rw [h, Polynomial.eval_zero])
  have nz' : HahnSeries.ofPowerSeries ℤ K (D : Series) ≠ 0 := fun h =>
    nz (Polynomial.coe_injective K (HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (h.trans (by rw [Polynomial.coe_zero, map_zero]))))
  refine ⟨algebraMap (Polynomial K) Rational N / algebraMap (Polynomial K) Rational D, ?_⟩
  rw [map_div₀, embed_polynomial, embed_polynomial, div_eq_iff nz', ← map_mul, mul_comm, eq]

/-- **From algebraic to linear relations.** If finitely many series `lambert ω_i`, with weights on powers of two,
are algebraically dependent over `K(z)`, a nontrivial combination over `K` of them lies in `K(z)`. -/
theorem exists_combination {n : Type*} [Fintype n] (ω : n → ℕ → K)
    (supp : ∀ i s, ω i s ≠ 0 → ∃ e, s = 2 ^ e)
    (dep : ¬ AlgebraicIndependent Rational fun i => HahnSeries.ofPowerSeries ℤ K (lambert (ω i))) :
    ∃ c : n → K, c ≠ 0 ∧ ∃ v : Rational, algebraMap Rational (LaurentSeries K) v =
      HahnSeries.ofPowerSeries ℤ K (∑ i, c i • lambert (ω i)) := by
  have step (ξ : Roots) (i : n) : ∃ r : Rational, algebraMap Rational (LaurentSeries K) r =
      HahnSeries.ofPowerSeries ℤ K (rescale ξ.1 (lambert (ω i)) - lambert (ω i)) := by
    obtain ⟨m, hm⟩ := ξ.2
    exact exists_fraction (rotate_sub_mem (supp i) hm)
  choose R hR using step
  have : CharZero Rational := charZero_of_injective_algebraMap (algebraMap K Rational).injective
  obtain ⟨c, ne, v, hv⟩ := Cocycles.exists_linear_relation turnRational turn turn_algebraMap
    (fun i => HahnSeries.ofPowerSeries ℤ K (lambert (ω i))) R
    (fun ξ i => by rw [hR, turn_ofPowerSeries, ← map_add, add_sub_cancel]) fixed_constant dep
  refine ⟨c, ne, v, hv.symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) Rational, embed_polynomial,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coe_C, ← map_mul,
    PowerSeries.smul_eq_C_mul]

/-- The value at a contracting point of `K` of a power series that is a rational function lies in `K`. -/
theorem rational_value {E : Type*} [NormedField E] [CompleteSpace E] (φ : K →+* E) {f : Series} {v : Rational}
    (hv : algebraMap Rational (LaurentSeries K) v = HahnSeries.ofPowerSeries ℤ K f) {β : K} {y : E}
    (hy : Absolute φ (φ β) f y) : ∃ a : K, y = φ a := by
  obtain ⟨N, ⟨D, hD⟩, cop, rfl⟩ := IsFractionRing.exists_reduced_fraction (A := Polynomial K) v
  have nz : D ≠ 0 := nonZeroDivisors.ne_zero hD
  have nz' : HahnSeries.ofPowerSeries ℤ K (D : Series) ≠ 0 := fun h =>
    nz (Polynomial.coe_injective K (HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (h.trans (by rw [Polynomial.coe_zero, map_zero]))))
  have eq : (D : Series) * f = N := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul, ← hv, IsFractionRing.mk'_eq_div, map_div₀, embed_polynomial, embed_polynomial,
      mul_div_cancel₀ _ nz']
  have prod := (absolutePolynomial φ β D).mul hy
  rw [eq] at prod
  have e : φ (D.eval β) * y = φ (N.eval β) := prod.1.unique (absolutePolynomial φ β N).1
  by_cases h : D.eval β = 0
  · exfalso
    rw [h, map_zero, zero_mul] at e
    have h' : N.eval β = 0 := φ.injective (by rw [← e, map_zero])
    have u := cop (Polynomial.dvd_iff_isRoot.mpr h') (Polynomial.dvd_iff_isRoot.mpr h)
    exact Polynomial.not_isUnit_X_sub_C β u
  · refine ⟨N.eval β / D.eval β, ?_⟩
    rw [map_div₀, eq_div_iff ((map_ne_zero φ).mpr h), mul_comm, e]

end
end CandidateI.Orbits.Dyadic
