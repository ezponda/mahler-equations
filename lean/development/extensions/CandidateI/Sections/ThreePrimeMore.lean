import CandidateI.Sections.ThreePrime

/-!
# Article I, Section 17, "A three-prime family": the reduced denominator and the relative area

* `three_reduced`, `three_denominator`: the denominator `∏_p (1 - X_p)` is reduced, and the support of the denominator of
  every reduced presentation of the symbol spans three dimensions. So Corollary 8.3 does not apply.
* `triangle_finite`, `triangle_pos`: the triangle has positive finite two-dimensional measure.
* `three_relative_area`: the relative area of the intersection of the triangle with a region `x ≥ b` is at most
  `(1 - ‖b‖₁)²`.
No external input is used.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset I4Base.Operators MeasureTheory
open CandidateI.Thin CandidateI.Thin.Final
open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover CandidateI.Trace.Examples
open scoped Classical

namespace CandidateI.Sections
noncomputable section

variable {S : Alphabet}

/-- `∏_p (1 - X_p)` and `∏_p X_p` have no common factor. -/
theorem three_reduced : IsRelPrime (∏ q : S, X q : MvPolynomial S K) (∏ q : S, (1 - X q) : MvPolynomial S K) := by
  refine IsRelPrime.prod_left fun r _ => ?_
  have pr : Prime (X r : MvPolynomial S K) := X_prime
  refine (pr.irreducible.isRelPrime_iff_not_dvd).2 fun h => ?_
  obtain ⟨q, -, a, ha⟩ := (Prime.dvd_finsetProd_iff pr _).1 h
  have z := congrArg (MvPolynomial.constantCoeff : MvPolynomial S K →+* K) ha
  rw [map_sub, map_one, map_mul, constantCoeff_X, constantCoeff_X, zero_mul, sub_zero] at z
  exact one_ne_zero z

/-- The support of the denominator of every reduced presentation `P/D` of the symbol of `ν_2 ν_3 ν_5` spans three
dimensions. Uses: none. -/
theorem three_denominator (P D : MvPolynomial three K) (rel : IsRelPrime P D)
    (eq : (D : RowRing three) * weightSymbol three = (P : RowRing three)) :
    Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (D.support : Set (three →₀ ℕ)))) = 3 := by
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : MvPolynomial three K, D₀ = ∏ q : three, (1 - X q) := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : MvPolynomial three K, P₀ = ∏ q : three, X q := ⟨_, rfl⟩
  have eq₀ : (D₀ : RowRing three) * weightSymbol three = (P₀ : RowRing three) := by
    rw [hD₀, hP₀]
    exact weight_symbol_eq
  have rel₀ : IsRelPrime P₀ D₀ := by
    rw [hD₀, hP₀]
    exact three_reduced
  have cross : P * D₀ = P₀ * D := by
    apply MvPolynomial.coe_injective three K
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eq, ← eq₀]
    ring
  have d₁ : D₀ ∣ D := rel₀.symm.dvd_of_dvd_mul_left ⟨P, by rw [← cross, mul_comm]⟩
  have d₂ : D ∣ D₀ := rel.symm.dvd_of_dvd_mul_left ⟨P₀, by rw [cross, mul_comm]⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd d₁ d₂
  obtain ⟨c, hc, e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have sup : D.support = D₀.support := by
    ext a
    rw [← hu, e, mem_support_iff, mem_support_iff, mul_comm, coeff_C_mul]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero hc.ne_zero h⟩
  rw [sup, hD₀]
  exact denominator_finrank

/-! ### The area of the triangle -/

theorem plane_measure : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
  have h := hausdorffMeasure_pi_real (ι := Fin 2)
  rwa [Fintype.card_fin, Nat.cast_ofNat] at h

/-- The coordinates at `2` and `3`. -/
def planeCoord (x : three → ℝ) : Fin 2 → ℝ := ![x p2, x p3]

/-- The point of the plane `∑ x_p = 1` with given coordinates at `2` and `3`. -/
def planeLift (y : Fin 2 → ℝ) : three → ℝ := fun q => if q = p2 then y 0 else if q = p3 then y 1 else 1 - y 0 - y 1

theorem planeCoord_lipschitz : LipschitzWith 1 planeCoord := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  fin_cases i
  · exact dist_le_pi_dist x y p2
  · exact dist_le_pi_dist x y p3

theorem planeLift_lipschitz : LipschitzWith 2 planeLift := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h0 := dist_le_pi_dist x y 0
  have h1 := dist_le_pi_dist x y 1
  have pos : 0 ≤ dist x y := dist_nonneg
  rw [Real.dist_eq] at h0 h1
  rw [dist_pi_le_iff (by positivity)]
  intro q
  rw [Real.dist_eq]
  change _ ≤ (2 : ℝ) * dist x y
  unfold planeLift
  split_ifs
  · linarith
  · linarith
  · rw [show 1 - x 0 - x 1 - (1 - y 0 - y 1) = -(x 0 - y 0) + -(x 1 - y 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    linarith

theorem planeLift_coord {x : three → ℝ} (hx : x ∈ Fam.simplex three) : planeLift (planeCoord x) = x := by
  have s : x p2 + (x p3 + x p5) = 1 := (sum_three x).symm.trans hx.2
  funext q
  unfold planeLift planeCoord
  rcases three_cases q with rfl | rfl | rfl
  · rw [ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (by simp), ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    change 1 - x p2 - x p3 = x p5
    linarith

theorem triangle_finite : μH[2] (Fam.simplex three) < ⊤ := by
  have sub : Fam.simplex three ⊆ planeLift '' Set.Icc (0 : Fin 2 → ℝ) 1 := fun x hx => by
    have le (q : three) : x q ≤ 1 := by
      rw [← hx.2]
      exact Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ q)
    refine ⟨planeCoord x, ⟨fun i => ?_, fun i => ?_⟩, planeLift_coord hx⟩
    · fin_cases i
      · exact hx.1 p2
      · exact hx.1 p3
    · fin_cases i
      · exact le p2
      · exact le p3
  refine (measure_mono sub).trans_lt ((planeLift_lipschitz.hausdorffMeasure_image_le zero_le_two _).trans_lt ?_)
  rw [plane_measure]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.coe_ne_top) isCompact_Icc.measure_lt_top

theorem triangle_pos : 0 < μH[2] (Fam.simplex three) := by
  have sub : (Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) (1 / 2)) ⊆ planeCoord '' Fam.simplex three := fun y hy => by
    have h0 := hy 0 (Set.mem_univ _)
    have h1 := hy 1 (Set.mem_univ _)
    have e2 : planeLift y p2 = y 0 := ite_eq_left rfl
    have e3 : planeLift y p3 = y 1 := by
      unfold planeLift
      rw [ite_eq_right (by simp), ite_eq_left rfl]
    have e5 : planeLift y p5 = 1 - y 0 - y 1 := by
      unfold planeLift
      rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    refine ⟨planeLift y, ⟨fun q => ?_, ?_⟩, ?_⟩
    · rcases three_cases q with rfl | rfl | rfl
      · rw [e2]
        exact h0.1.le
      · rw [e3]
        exact h1.1.le
      · rw [e5]
        linarith [h0.2, h1.2]
    · refine (sum_three (planeLift y)).trans ?_
      rw [e2, e3, e5]
      ring
    · funext i
      fin_cases i
      · exact e2
      · exact e3
  have pos : 0 < volume (Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) (1 / 2)) :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).measure_pos volume
      ⟨fun _ => 1 / 4, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  refine pos.trans_le ?_
  rw [← plane_measure]
  refine (measure_mono sub).trans ((planeCoord_lipschitz.hausdorffMeasure_image_le zero_le_two _).trans ?_)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]

/-- **Section 17, "A three-prime family"**: the two facts that complete `three_prime_family`.
(1) The denominator `∏_p (1 - X_p)` of the symbol is reduced, and the support of the denominator of every reduced
presentation of the symbol spans three dimensions.
(2) The triangle has positive finite area, and the relative area of its intersection with a region `x ≥ b`, `b ≥ 0`, is at
most `(1 - ‖b‖₁)²`.
Uses: none. Difference: the area is the two-dimensional Hausdorff measure. -/
theorem three_relative_area :
    (IsRelPrime (∏ q : three, X q : MvPolynomial three K) (∏ q : three, (1 - X q) : MvPolynomial three K) ∧
      ∀ P D : MvPolynomial three K, IsRelPrime P D →
        (D : RowRing three) * weightSymbol three = (P : RowRing three) →
        Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (D.support : Set (three →₀ ℕ)))) = 3) ∧
    0 < μH[2] (Fam.simplex three) ∧ μH[2] (Fam.simplex three) < ⊤ ∧
    ∀ b : three → ℝ, (∀ p, 0 ≤ b p) → μH[2] {x ∈ Fam.simplex three | ∀ p, b p ≤ x p} / μH[2] (Fam.simplex three) ≤
      ENNReal.ofReal ((1 - ∑ p, b p) ^ 2) :=
  ⟨⟨three_reduced, three_denominator⟩, triangle_pos, triangle_finite, fun b _ => ENNReal.div_le_of_le_mul (region_area b)⟩

end
end CandidateI.Sections
