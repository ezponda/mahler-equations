import ArticleOne.I4DispersaIntegerMeasure
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

noncomputable section
namespace I4Dispersa.Printed
open NumberField MvPolynomial Finset Real
open scoped NumberField Classical

variable {K J : Type} [Field K] [NumberField K]

/-- A common positive denominator, with equality of supports after clearing. -/
theorem clearDenominators (P : MvPolynomial J K) :
    ∃ (D : ℕ) (Q : MvPolynomial J (𝓞 K)), 0 < D ∧
      MvPolynomial.map (algebraMap (𝓞 K) K) Q = C (D : K) * P ∧
      Q.support = P.support := by
  obtain ⟨d, nd, hd⟩ := exists_integral_multiples ℤ ℚ
    (P.support.image fun i => P.coeff i)
  have bd (i : P.support) : IsIntegral ℤ ((d.natAbs : K) * P.coeff i) := by
    have h := hd (P.coeff i) (mem_image_of_mem _ i.property)
    rcases d.eq_nat_or_neg with ⟨n, e | e⟩
    · simpa [e, zsmul_eq_mul] using h
    · simpa [e, zsmul_eq_mul] using h.neg
  let liftCoeff (i : P.support) : 𝓞 K :=
    ⟨(d.natAbs : K) * P.coeff i, show _ ∈ integralClosure ℤ K from bd i⟩
  let Q : MvPolynomial J (𝓞 K) :=
    ∑ i : P.support, monomial i.val (liftCoeff i)
  have eq : MvPolynomial.map (algebraMap (𝓞 K) K) Q = C (d.natAbs : K) * P := by
    unfold Q
    rw [map_sum]
    calc
      _ = ∑ i : P.support, monomial i.val ((d.natAbs : K) * P.coeff i) := by
        apply sum_congr rfl
        intro i _
        rw [map_monomial]
        rfl
      _ = C (d.natAbs : K) * P := by
        rw [Finset.sum_coe_sort (f := fun i => monomial i ((d.natAbs : K) * P.coeff i))]
        conv_rhs => rw [P.as_sum, mul_sum]
        simp only [C_mul_monomial]
  have dp := Int.natAbs_pos.mpr nd
  refine ⟨d.natAbs, Q, dp, eq, ?_⟩
  have od : (d.natAbs : K) ≠ 0 := Nat.cast_ne_zero.mpr dp.ne'
  ext i
  rw [mem_support_iff, mem_support_iff,
    ← map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective,
    ← coeff_map, eq, coeff_C_mul]
  exact ⟨right_ne_zero_of_mul, mul_ne_zero od⟩

/-- Clearing denominators preserves the degree and scales the value at any point. -/
theorem clearEvaluation (P : MvPolynomial J K) (τ : K →+* ℂ) (ξ : J → ℂ) :
    ∃ (D : ℕ) (Q : MvPolynomial J (𝓞 K)), 0 < D ∧
      MvPolynomial.map (algebraMap (𝓞 K) K) Q = C (D : K) * P ∧
      Q.totalDegree = P.totalDegree ∧
      eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ Q = (D : ℂ) * eval₂Hom τ ξ P := by
  obtain ⟨D,Q,dp,eq,supp⟩ := clearDenominators P
  refine ⟨D,Q,dp,eq,?_,?_⟩
  · unfold totalDegree
    rw [supp]
  · rw [← eval₂Hom_map_hom, eq, map_mul, eval₂Hom_C, map_natCast]

/-- The same coefficient height, now for polynomials over the number field. -/
def fieldHeight (P : MvPolynomial J K) :=
  height (RingHom.id K) (fun σ : K →ₐ[ℚ] ℂ => σ.toRingHom) P

omit [NumberField K] in
theorem height_nonneg {R I : Type} [CommRing R] [Fintype I] (ι : R →+* K)
    (σ : I → K →+* ℂ) (P : MvPolynomial J R) : 0 ≤ height ι σ P := by
  unfold height
  exact log_nonneg (le_sup' id (mem_insert_self _ _))

omit [NumberField K] in
theorem height_le_of_coeff {R I : Type} [CommRing R] [Fintype I] (ι : R →+* K)
    (σ : I → K →+* ℂ) (P : MvPolynomial J R) {h : ℝ} (hn : 0 ≤ h)
    (bound : ∀ i ∈ P.support, ∀ j, ‖σ j (ι (P.coeff i))‖ ≤ exp h) :
    height ι σ P ≤ h := by
  unfold height
  have b : ∀ x ∈ insert (1:ℝ) ((P.support ×ˢ (univ : Finset I)).image
      (fun z => ‖σ z.2 (ι (P.coeff z.1))‖)), x ≤ exp h := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact one_le_exp_iff.mpr hn
    · obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hx
      exact bound i (mem_product.mp hi).1 j
  have supBound := Finset.sup'_le (insert_nonempty _ _) id b
  rw [← log_exp h]
  apply log_le_log _ supBound
  exact zero_lt_one.trans_le (le_sup' id (mem_insert_self _ _))

/-- Clearing a positive-degree polynomial and bounding the cost of the same denominator. -/
theorem clearPositiveHeight (P : MvPolynomial J K) (degree : 0 < P.totalDegree)
    (τ : K →+* ℂ) (ξ : J → ℂ) :
    ∃ (D : ℕ) (Q : MvPolynomial J (𝓞 K)), 0 < D ∧ Q ≠ 0 ∧
      Q.totalDegree = P.totalDegree ∧
      fieldHeight P ≤ integerHeight Q ∧ integerHeight Q ≤ fieldHeight P + log (D : ℝ) ∧
      eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ Q = (D : ℂ) * eval₂Hom τ ξ P := by
  obtain ⟨D,Q,dp,eq,de,ev⟩ := clearEvaluation P τ ξ
  have d1 : (1:ℝ) ≤ D := by exact_mod_cast dp
  have coefficient (i : J →₀ ℕ) : (Q.coeff i : K) = (D:K)*P.coeff i := by
    simpa only [coeff_map, coeff_C_mul] using congrArg (fun A : MvPolynomial J K => A.coeff i) eq
  refine ⟨D,Q,dp,?_,de,?_,?_,ev⟩
  · intro z
    rw [z,totalDegree_zero] at de
    omega
  · apply height_le_of_coeff _ _ P (height_nonneg _ _ Q)
    intro i _ σ
    change ‖σ (P.coeff i)‖ ≤ exp (integerHeight Q)
    have b : ‖σ (Q.coeff i : K)‖ ≤ exp (integerHeight Q) := by
      obtain ⟨y,ye,yb⟩ := integerCoeff Q i
      simpa only [ye, coeff_map] using yb σ
    rw [coefficient,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at b
    exact (le_mul_of_one_le_left (norm_nonneg _) d1).trans b
  · apply height_le_of_coeff _ _ Q (add_nonneg (height_nonneg _ _ P) (log_nonneg d1))
    intro i _ σ
    change ‖σ (Q.coeff i : K)‖ ≤ exp (fieldHeight P + log (D:ℝ))
    obtain ⟨x,xe,xb⟩ := transfer (RingHom.id K) (fun σ : K →ₐ[ℚ] ℂ => σ.toRingHom) P i
    have hex : x = P.coeff i := by simpa only [coeff_map, RingHom.id_apply] using xe
    rw [coefficient,map_mul,map_natCast,norm_mul,Complex.norm_natCast,exp_add,
      exp_log (zero_lt_one.trans_le d1),mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [fieldHeight,hex] using xb σ) (by positivity)

/-- Transfer an integral measure to a field polynomial with the cost of its denominator. -/
theorem positiveMeasureAfterClearing (τ : K →+* ℂ) (ξ : J → ℂ) {u : ℕ} {C δ h₀ : ℝ}
    (bound : ∀ Q : MvPolynomial J (𝓞 K), Q ≠ 0 → Q.totalDegree ≤ u →
      let h := integerHeight Q
      h₀ ≤ h → exp (-(C*h*exp (C*(log h)^(1-δ)))) ≤
        ‖eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ Q‖)
    (P : MvPolynomial J K) (degree : 0 < P.totalDegree) (du : P.totalDegree ≤ u)
    (heightLower : h₀ ≤ fieldHeight P) :
    ∃ (D : ℕ) (Q : MvPolynomial J (𝓞 K)), 0 < D ∧ Q.totalDegree = P.totalDegree ∧
      fieldHeight P ≤ integerHeight Q ∧ integerHeight Q ≤ fieldHeight P + log (D : ℝ) ∧
      eval₂Hom τ ξ P ≠ 0 ∧
      (let h := integerHeight Q;
       -(C*h*exp (C*(log h)^(1-δ))) - log (D : ℝ) ≤ log ‖eval₂Hom τ ξ P‖) := by
  obtain ⟨D,Q,dp,nz,de,hl,hu,eq⟩ := clearPositiveHeight P degree τ ξ
  have b := bound Q nz (de.le.trans du) (heightLower.trans hl)
  rw [eq,norm_mul,Complex.norm_natCast] at b
  let h := integerHeight Q
  have pd : 0 < (D : ℝ) := Nat.cast_pos.mpr dp
  have expBound :
      exp (-(C*h*exp (C*(log h)^(1-δ))) - log (D : ℝ)) ≤ ‖eval₂Hom τ ξ P‖ := by
    rw [exp_sub, exp_log pd]
    exact (div_le_iff₀ pd).mpr (by simpa only [mul_comm] using b)
  obtain ⟨nonzero,logBound⟩ := nonzero_and_log expBound
  exact ⟨D,Q,dp,de,hl,hu,nonzero,logBound⟩

end I4Dispersa.Printed
