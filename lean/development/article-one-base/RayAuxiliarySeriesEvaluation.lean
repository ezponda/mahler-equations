import Exact.Rational
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Evaluation of absolutely convergent multivariate series for the
analytic remainder of the reciprocal auxiliary argument. -/
namespace ArticleI.Manuscript

open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def rayMvTerm {I L : Type} [Fintype I] [CommRing L]
    (e : L →+* ℂ) (z : I → ℂ) (f : MvPowerSeries I L) (a : I →₀ ℕ) : ℂ :=
  e (MvPowerSeries.coeff a f) * ∏ i, z i ^ a i

theorem rayMvTerm_mul {I L : Type} [Fintype I] [CommRing L]
    (e : L →+* ℂ) (z : I → ℂ) (f g : MvPowerSeries I L) :
    ∀ a, rayMvTerm e z (f*g) a =
      ∑ p ∈ Finset.antidiagonal a, rayMvTerm e z f p.1 * rayMvTerm e z g p.2 := by
  classical
  intro a
  unfold rayMvTerm
  rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_mul, ← Finset.mem_antidiagonal.mp hp]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ac_rfl

private theorem rayCauchyAntidiagonal {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A]
    (F G : A → ℂ) {u v : ℂ}
    (af : Summable (fun a => ‖F a‖)) (ag : Summable (fun a => ‖G a‖))
    (hf : HasSum F u) (hg : HasSum G v) :
    let product (a : A) := ∑ p ∈ Finset.antidiagonal a, F p.1 * G p.2
    Summable (fun a => ‖product a‖) ∧ HasSum product (u*v) := by
  let f (a : A) := ‖F a‖
  let g (a : A) := ‖G a‖
  let product (a : A) := ∑ p ∈ Finset.antidiagonal a, F p.1 * G p.2
  have pairs : Summable (fun p : A × A => f p.1 * g p.2) :=
    Summable.mul_of_nonneg (f := f) (g := g) af ag (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have summableNorm := summable_sum_mul_antidiagonal_of_summable_mul pairs
  have absolute : Summable (fun a => ‖product a‖) := by
    refine summableNorm.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_mul_le (F p.1) (G p.2))
  have equality :=
    hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable
      (summable_mul_of_summable_norm af ag)
  rw [hf.tsum_eq, hg.tsum_eq] at equality
  change u*v = ∑' a, product a at equality
  exact ⟨absolute, equality.symm ▸ absolute.of_norm.hasSum⟩

/-- The absolutely convergent product and its value come from the
same multivariate coefficient formula. -/
theorem rayMvSeries_mul {I L : Type} [Fintype I] [CommRing L]
    (e : L →+* ℂ) (z : I → ℂ) {f g : MvPowerSeries I L} {u v : ℂ}
    (af : Summable (fun a => ‖rayMvTerm e z f a‖))
    (ag : Summable (fun a => ‖rayMvTerm e z g a‖))
    (hf : HasSum (rayMvTerm e z f) u) (hg : HasSum (rayMvTerm e z g) v) :
    Summable (fun a => ‖rayMvTerm e z (f*g) a‖) ∧ HasSum (rayMvTerm e z (f*g)) (u*v) := by
  classical
  have eq := funext (rayMvTerm_mul e z f g)
  rw [eq]
  exact rayCauchyAntidiagonal _ _ af ag hf hg

/-- The coefficient inclusion along the (i)-th axis of the
multivariate series ring. -/
noncomputable def rayCoordinateSeries {I : Type} (i : I) (f : Series) : MvPowerSeries I K :=
  fun a => if Finsupp.single i (a i) = a then PowerSeries.coeff (a i) f else 0

/-- The local coefficient inclusion reuses the actual one-variable
convergence. Its multivariate support is the selected coordinate. -/
theorem rayMvSeries_coordinate {I : Type} [Fintype I] (i : I) (z : I → ℂ)
    (f : Series) (conv : Converges f) (inside : ‖z i‖ < 1) :
    Summable (fun a => ‖rayMvTerm embed z (rayCoordinateSeries i f) a‖) ∧
      HasSum (rayMvTerm embed z (rayCoordinateSeries i f)) (∑' n, term f (z i) n) := by
  classical
  let single : ℕ → I →₀ ℕ := Finsupp.single i
  have ins (n : ℕ) :
      rayMvTerm embed z (rayCoordinateSeries i f) (single n) = term f (z i) n := by
    unfold rayMvTerm term
    have read : MvPowerSeries.coeff (single n) (rayCoordinateSeries i f) = PowerSeries.coeff n f := by
      change (if Finsupp.single i ((single n) i) = single n
        then PowerSeries.coeff ((single n) i) f else 0) = PowerSeries.coeff n f
      simp [single]
    rw [read, Finset.prod_eq_single i]
    · rw [Finsupp.single_eq_same]
    · intro j _ ne
      rw [Finsupp.single_eq_of_ne ne, pow_zero]
    · simp
  have outside (a : I →₀ ℕ) (absent : a ∉ Set.range single) :
      rayMvTerm embed z (rayCoordinateSeries i f) a = 0 := by
    unfold rayMvTerm
    have offAxis : Finsupp.single i (a i) ≠ a := fun eq => absent ⟨a i, eq⟩
    change embed (if Finsupp.single i (a i) = a then PowerSeries.coeff (a i) f else 0) * _ = 0
    rw [if_neg offAxis, map_zero, zero_mul]
  have injective : Function.Injective single := Finsupp.single_injective i
  have absolutely := conv (z i) inside
  constructor
  · have hs : HasSum (fun a => ‖rayMvTerm embed z (rayCoordinateSeries i f) a‖)
        (∑' n, ‖term f (z i) n‖) := by
      rw [← injective.hasSum_iff (fun a ha => by rw [outside a ha, norm_zero])]
      simpa only [Function.comp_def, ins] using absolutely.hasSum
    exact hs.summable
  · rw [← injective.hasSum_iff outside]
    simpa only [Function.comp_def, ins] using absolutely.of_norm.hasSum

private theorem rayMvSeries_one {I : Type} [Fintype I] (z : I → ℂ) :
    Summable (fun a => ‖rayMvTerm embed z (1 : MvPowerSeries I K) a‖) ∧
      HasSum (rayMvTerm embed z (1 : MvPowerSeries I K)) 1 := by
  classical
  have off (a : I →₀ ℕ) (ha : a ∉ ({0} : Finset (I →₀ ℕ))) :
      rayMvTerm embed z (1 : MvPowerSeries I K) a = 0 := by
    have ne : a ≠ 0 := by simpa using ha
    simp [rayMvTerm, MvPowerSeries.coeff_one, ne]
  have atZero : rayMvTerm embed z (1 : MvPowerSeries I K) 0 = 1 := by
    simp [rayMvTerm, MvPowerSeries.coeff_one]
  constructor
  · have abs (a : I →₀ ℕ) (ha : a ∉ ({0} : Finset (I →₀ ℕ))) :
        ‖rayMvTerm embed z (1 : MvPowerSeries I K) a‖ = 0 := by rw [off a ha, norm_zero]
    exact (hasSum_sum_of_ne_finset_zero abs).summable
  · simpa only [Finset.sum_singleton, atZero] using hasSum_sum_of_ne_finset_zero off

private theorem rayMvSeries_pow {I : Type} [Fintype I] (z : I → ℂ)
    {f : MvPowerSeries I K} {u : ℂ}
    (af : Summable (fun a => ‖rayMvTerm embed z f a‖)) (hf : HasSum (rayMvTerm embed z f) u) :
    ∀ n : ℕ, Summable (fun a => ‖rayMvTerm embed z (f^n) a‖) ∧
      HasSum (rayMvTerm embed z (f^n)) (u^n) := by
  intro n
  induction n with
  | zero => simpa only [pow_zero] using rayMvSeries_one z
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact rayMvSeries_mul embed z ih.1 af ih.2 hf

/-- The formal companion monomial evaluates to the actual product
of the absolutely convergent companion values on the polydisc. -/
theorem rayMvSeries_monomial {I S : Type} [Fintype I]
    (point : I → ℂ) (coord : S → I) (x : S → Series) (conv : ∀ j, Converges (x j))
    (inside : ∀ i, ‖point i‖ < 1) (a : S →₀ ℕ) :
    let f := ∏ j ∈ a.support, (rayCoordinateSeries (coord j) (x j))^a j
    let value := ∏ j ∈ a.support, (∑' n, term (x j) (point (coord j)) n)^a j
    Summable (fun u => ‖rayMvTerm embed point f u‖) ∧ HasSum (rayMvTerm embed point f) value := by
  classical
  have bound (s : Finset S) :
      let f := ∏ j ∈ s, (rayCoordinateSeries (coord j) (x j))^a j
      let value := ∏ j ∈ s, (∑' n, term (x j) (point (coord j)) n)^a j
      Summable (fun u => ‖rayMvTerm embed point f u‖) ∧ HasSum (rayMvTerm embed point f) value := by
    dsimp only
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using rayMvSeries_one point
    | insert j s absent ih =>
      rw [Finset.prod_insert absent, Finset.prod_insert absent]
      obtain ⟨av, hv⟩ := rayMvSeries_coordinate (coord j) point (x j) (conv j) (inside (coord j))
      obtain ⟨ap, hp⟩ := rayMvSeries_pow point av hv (a j)
      exact rayMvSeries_mul embed point ap ih.1 hp ih.2
  exact bound a.support

/-- The companion monomials have absolutely summable coefficients
with the same degree weight used in the Taylor-tail comparison. -/
theorem rayMvSeries_monomial_radius {I S : Type} [Fintype I] (r : ℝ) (nonneg : 0 ≤ r) (small : r < 1)
    (coord : S → I) (x : S → Series) (conv : ∀ j, Converges (x j)) (a : S →₀ ℕ) :
    let f := ∏ j ∈ a.support, (rayCoordinateSeries (coord j) (x j))^a j
    Summable (fun u : I →₀ ℕ => ‖embed (MvPowerSeries.coeff u f)‖ * r^(∑ i, u i)) := by
  let z (_ : I) := (r : ℂ)
  have size (i : I) : ‖z i‖ < 1 := by
    simpa only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonneg] using small
  have absolute := (rayMvSeries_monomial z coord x conv size a).1
  simpa only [rayMvTerm, norm_mul, norm_prod, norm_pow, z, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg nonneg, Finset.prod_pow_eq_pow_sum] using absolute

end ArticleI.Manuscript
