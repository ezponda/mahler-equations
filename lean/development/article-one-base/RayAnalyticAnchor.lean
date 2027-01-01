import RayAlgebraicRelationIdeal

/-! Selection of the orbit point for a local algebraic branch. The
discriminant, constant determinant coefficient and denominators can
be avoided simultaneously inside every prescribed neighborhood of zero. -/
namespace ArticleI.Manuscript
open Filter
open scoped Topology

set_option autoImplicit false

theorem reciprocalRay_analyticAnchor (subspace : RationalPadicSubspaceTheorem)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℕ) (hb : 2 ≤ b) {W : Set ℕ} (large : RayPiecewiseSyndetic W)
    (markers : J → MvPolynomial I K) (nonzero : ∀ j, markers j ≠ 0)
    (ρ : ℝ) (hp : 0 < ρ) (N : ℕ) :
    let x (t : ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ k i t)
    ∃ t ∈ W, N ≤ t ∧ (∀ i, ‖x t i‖ < ρ) ∧
      ∀ j, MvPolynomial.eval₂ embed (x t) (markers j) ≠ 0 := by
  let β := (b : ℝ)⁻¹
  let x (t : ℕ) (i : I) := (β : ℂ) ^ (q i ^ k i t)
  have big : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have bp : 0 < β := inv_pos.mpr (zero_lt_one.trans big)
  have bl : β < 1 := inv_lt_one_of_one_lt₀ big
  have Bnorm : ‖(β : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos bp] using bl
  have depth := (rayCommonScaleOfBoundedDepthError q hq k E error).1
  have tends (i : I) : Tendsto (fun t => x t i) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Bnorm).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < q i by have := hq i; omega)).comp (depth i))
  have small : ∀ᶠ t : ℕ in atTop, ∀ i, ‖x t i‖ < ρ := by
    refine eventually_all.mpr fun i => ?_
    have h := Metric.tendsto_nhds.mp (tends i) ρ hp
    simpa only [dist_zero_right] using h
  have avoid : ∀ᶠ t : ℕ in atTop, ∀ j, MvPolynomial.eval₂ embed (x t) (markers j) ≠ 0 :=
    eventually_all.mpr fun j =>
      scalarAlgebraicPolynomialEventuallyNonzero subspace q hq independent k E error
        β bp bl (markers j) (nonzero j)
  obtain ⟨N₀, above⟩ := eventually_atTop.mp (small.and avoid)
  obtain ⟨B, levels⟩ := large.tail (max N N₀)
  obtain ⟨a, span⟩ := levels 0
  obtain ⟨t, ⟨ht, htN⟩, _, _⟩ := span a le_rfl (by simp)
  have reads := above t (le_trans (le_max_right _ _) htN)
  have xEq : x t = fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
    funext i
    simp only [x, β, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [xEq] at reads
  exact ⟨t, ht, le_trans (le_max_left _ _) htN, reads.1, reads.2⟩

end ArticleI.Manuscript
