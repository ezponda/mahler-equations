import CandidateI.Thin.FinalStatement
import ArticleOne.I4ContactoAffineHouse
import Mathlib.NumberTheory.NumberField.House

/-!
# Theorem `thin` of Article I: from `R` to `R₀ = a R₂`

Article I, `papers/I/thin.tex`, "Proof of Theorem `thin`(a) and (b)": a polynomial `R` over `E₀` of
degree at most `u` is transformed by a fixed substitution with coefficients in a number field
`E ⊃ E₀` into `R₂`, and `R₀ = a R₂` has integral coefficients, where `a` is a positive integer
with `log a` and `ℓ(R₀)` bounded by a constant times `1 + h_aff(R)`.

`ell R₀ = log(2 + max_{σ,ν} |σ R_{0,ν}|)` is the quantity `ℓ(R)` of Lemma `transfer`.

The paper takes for `a` the absolute norm of the denominator ideal of the coefficients of `R₂`;
here `a` is a product of denominators of the coefficients of `R` (bounded by the height with
Mathlib's `natDenominator_le_mulHeight₁`) and of a fixed denominator of the substitution. The
constant depends on `u`, the substitution and the fields only.
-/

set_option autoImplicit false
open ArticleI MvPolynomial Finset NumberField Real I4Contacto
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

variable {I J : Type} [Fintype I]

/-- `ℓ(R₀) = log(2 + max |σ R_{0,ν}|)` over the embeddings `σ` and the coefficients. -/
def ell {E : Type} [Field E] [NumberField E] (R₀ : MvPolynomial J (𝓞 E)) : ℝ :=
  Real.log (2 + ⨆ m : R₀.support, house ((R₀.coeff m : 𝓞 E) : E))

section Bounds
variable {E : Type} [Field E] [NumberField E]

theorem sup_house_nonneg (R₀ : MvPolynomial J (𝓞 E)) :
    0 ≤ ⨆ m : R₀.support, house ((R₀.coeff m : 𝓞 E) : E) :=
  Real.iSup_nonneg fun _ => house_nonneg _

theorem ell_nonneg (R₀ : MvPolynomial J (𝓞 E)) : 0 ≤ ell R₀ :=
  Real.log_nonneg (by linarith [sup_house_nonneg R₀])

theorem ell_le {R₀ : MvPolynomial J (𝓞 E)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m, house ((R₀.coeff m : 𝓞 E) : E) ≤ B) : ell R₀ ≤ Real.log (2 + B) := by
  refine Real.log_le_log (by linarith [sup_house_nonneg R₀]) ?_
  have : ⨆ m : R₀.support, house ((R₀.coeff m : 𝓞 E) : E) ≤ B :=
    Real.iSup_le (fun m => h m) hB
  linarith

theorem house_le_ell (R₀ : MvPolynomial J (𝓞 E)) (m : J →₀ ℕ) :
    house ((R₀.coeff m : 𝓞 E) : E) ≤ exp (ell R₀) := by
  have h0 := sup_house_nonneg R₀
  unfold ell
  rw [exp_log (by linarith)]
  by_cases hm : m ∈ R₀.support
  · have := le_ciSup (f := fun m : R₀.support => house ((R₀.coeff m : 𝓞 E) : E))
      (Set.finite_range _).bddAbove ⟨m, hm⟩
    simp only at this
    linarith
  · have z : house ((0 : 𝓞 E) : E) = 0 := by
      simp [house]
    rw [notMem_support_iff.mp hm, z]
    linarith

theorem house_le_of {x : E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ B) : house x ≤ B := by
  unfold house
  exact (pi_norm_le_iff_of_nonneg hB).mpr h

/-- A conjugate of `x` is bounded by the multiplicative height of `x`. -/
theorem embedding_le_mulHeight₁ (σ : E →+* ℂ) (x : E) : ‖σ x‖ ≤ Height.mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  let v := InfinitePlace.mk σ
  have hv : ‖σ x‖ = v x := (InfinitePlace.apply σ x).symm
  have f1 : ∀ w : InfinitePlace E, 1 ≤ max (w x) 1 ^ w.mult := fun w =>
    one_le_pow₀ (le_max_right _ _)
  have h1 : max (v x) 1 ^ v.mult ≤ ∏ w : InfinitePlace E, max (w x) 1 ^ w.mult := by
    rw [← mul_prod_erase univ _ (mem_univ v)]
    exact le_mul_of_one_le_right (zero_le_one.trans (f1 v)) (Finset.one_le_prod₀ fun w _ => f1 w)
  have h2 : v x ≤ max (v x) 1 ^ v.mult :=
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) v.mult_pos.ne')
  have h3 : (1 : ℝ) ≤ ∏ᶠ w : FinitePlace E, max (w x) 1 :=
    one_le_finprod fun _ => le_max_right _ _
  rw [hv]
  calc v x ≤ ∏ w : InfinitePlace E, max (w x) 1 ^ w.mult := h2.trans h1
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod₀ fun w _ => f1 w)) h3

end Bounds

variable {E₀ : Type} [Field E₀] [NumberField E₀]

omit [Fintype I] in
theorem haff_nonneg (R : MvPolynomial I E₀) : 0 ≤ haff R :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

omit [Fintype I] in
/-- The height of each coefficient is bounded by that of the augmented vector. -/
theorem coeff_height (R : MvPolynomial I E₀) (m : I →₀ ℕ) :
    Height.mulHeight₁ (R.coeff m) ≤ exp (Module.finrank ℚ E₀ * haff R) := by
  have e0 : (Module.finrank ℚ E₀ : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have eq : exp (Module.finrank ℚ E₀ * haff R) = Height.mulHeight (coeffVector R) := by
    unfold haff
    rw [mul_div_cancel₀ _ e0, Height.logHeight_eq_log_mulHeight, exp_log (Height.mulHeight_pos _)]
  rw [eq]
  by_cases hm : m ∈ R.support
  · have : ![R.coeff m, 1] = coeffVector R ∘ ![some ⟨m, hm⟩, none] := by
      ext i
      fin_cases i <;> rfl
    rw [Height.mulHeight₁_eq_mulHeight, this]
    exact Height.mulHeight_comp_le _ _
  · rw [notMem_support_iff.mp hm, Height.mulHeight₁_zero]
    exact Height.one_le_mulHeight _

theorem numeric_ell {A n e₀ h l : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (he : 0 ≤ e₀) (hh : 0 ≤ h)
    (hl : 0 ≤ l) : Real.log (2 + A * exp ((n + 1) * (e₀ * h))) ≤
      (Real.log (2 + A) + l + (n + 1) * e₀) * (1 + h) := by
  have px : 0 ≤ (n + 1) * (e₀ * h) := by positivity
  have x1 : (1 : ℝ) ≤ exp ((n + 1) * (e₀ * h)) := one_le_exp px
  have x2 : 2 + A * exp ((n + 1) * (e₀ * h)) ≤ (2 + A) * exp ((n + 1) * (e₀ * h)) := by
    rw [add_mul 2 A]
    linarith
  have lA : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
  refine (Real.log_le_log (by positivity) x2).trans ?_
  rw [Real.log_mul (by positivity) (exp_pos _).ne', log_exp]
  nlinarith [mul_nonneg lA hh, mul_nonneg hl hh, mul_nonneg he hh, mul_nonneg hn he]

/-- **From `R` to `R₀`.** A fixed substitution `Y_i ↦ q_i` with coefficients in `E ⊃ E₀`
(through `ι`), applied to a polynomial `R` over `E₀` of degree at most `u` and multiplied by a
positive integer `a`, gives `R₀ ∈ 𝓞_E[Y]` with `log a, ℓ(R₀) ≤ C (1 + h_aff(R))`. -/
theorem clear_substitute {E : Type} [Field E] [NumberField E] (ι : E₀ →+* E)
    (q : I → MvPolynomial J E) (u : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
      ∃ (a : ℕ) (R₀ : MvPolynomial J (𝓞 E)), 0 < a ∧
        MvPolynomial.map (algebraMap (𝓞 E) E) R₀ =
          MvPolynomial.C (a : E) * eval₂Hom (MvPolynomial.C.comp ι) q R ∧
        Real.log a ≤ C * (1 + haff R) ∧ ell R₀ ≤ C * (1 + haff R) := by
  let T := simplex I u
  let Z (e : I →₀ ℕ) : MvPolynomial J E := e.prod fun i n => q i ^ n
  let s : Finset E := T.biUnion fun e => (Z e).support.image (Z e).coeff
  obtain ⟨z, zne, hz⟩ := exists_integral_multiples ℤ ℚ s
  let D₁ := z.natAbs
  have pD₁ : 0 < D₁ := Int.natAbs_pos.mpr zne
  have int₁ : ∀ e ∈ T, ∀ j, IsIntegral ℤ ((D₁ : E) * (Z e).coeff j) := by
    intro e he j
    by_cases hj : j ∈ (Z e).support
    · have v := hz _ (mem_biUnion.mpr ⟨e, he, mem_image_of_mem _ hj⟩)
      rw [Algebra.smul_def, show algebraMap ℤ E z = (z : E) by simp] at v
      have cast : (D₁ : E) = ((z.natAbs : ℤ) : E) := (Int.cast_natCast _).symm
      rw [cast, Int.natCast_natAbs]
      rcases abs_choice z with h | h <;> rw [h]
      · exact v
      · rw [Int.cast_neg, neg_mul]
        exact v.neg
    · rw [notMem_support_iff.mp hj, mul_zero]
      exact isIntegral_zero
  let W := ∑ e ∈ T, ∑ j ∈ (Z e).support, house ((D₁ : E) * (Z e).coeff j)
  have pW : 0 ≤ W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => house_nonneg _
  have hW : ∀ e ∈ T, ∀ j, ∀ σ : E →+* ℂ, ‖σ ((D₁ : E) * (Z e).coeff j)‖ ≤ W := by
    intro e he j σ
    by_cases hj : j ∈ (Z e).support
    · refine (norm_embedding_le_house _ σ).trans ?_
      refine (single_le_sum (f := fun j => house ((D₁ : E) * (Z e).coeff j))
        (fun _ _ => house_nonneg _) hj).trans ?_
      exact single_le_sum (f := fun e => ∑ j ∈ (Z e).support, house ((D₁ : E) * (Z e).coeff j))
        (fun _ _ => sum_nonneg fun _ _ => house_nonneg _) he
    · rw [notMem_support_iff.mp hj, mul_zero, map_zero, norm_zero]
      exact pW
  let n : ℕ := T.card
  let e₀ : ℝ := Module.finrank ℚ E₀
  have pe₀ : 0 ≤ e₀ := Nat.cast_nonneg _
  let A := 1 + n * W
  have pA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pW)
  have pA0 : 0 ≤ A := zero_le_one.trans pA
  clear_value W
  have lA : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
  have lD : 0 ≤ Real.log D₁ := Real.log_natCast_nonneg _
  refine ⟨Real.log (2 + A) + Real.log D₁ + (n + 1) * e₀, by positivity, fun R deg => ?_⟩
  have ph := haff_nonneg R
  set h := haff R
  let N (e : I →₀ ℕ) : ℕ := Algebra.natDenominator (R.coeff e)
  have pN : ∀ e, 0 < N e := fun e => Nat.pos_of_ne_zero
    (IsAlgebraic.natDenominator_ne_zero ((IsFractionRing.isAlgebraic_iff ℤ ℚ E₀).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R.coeff e))))
  let DR := ∏ e ∈ T, N e
  have pDR : 0 < DR := prod_pos fun e _ => pN e
  have bN : ∀ e, (N e : ℝ) ≤ exp (e₀ * h) := fun e =>
    (natDenominator_le_mulHeight₁ _).trans (coeff_height R e)
  have bDR : (DR : ℝ) ≤ exp (n * (e₀ * h)) := by
    rw [exp_nat_mul]
    simp only [DR, Nat.cast_prod]
    exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun e _ => bN e).trans
      (by rw [prod_const])
  have intR : ∀ e ∈ T, IsIntegral ℤ ((DR : E₀) * R.coeff e) := by
    intro e he
    have h1 := Algebra.isIntegral_natDenominator_smul (R.coeff e)
    have h2 : (DR : E₀) * R.coeff e =
        ((∏ e' ∈ T.erase e, N e' : ℕ) : E₀) * (N e • R.coeff e) := by
      simp only [DR, ← mul_prod_erase T N he, Nat.cast_mul, nsmul_eq_mul]
      ring
    rw [h2]
    exact (isIntegral_natCast _).mul h1
  let a := DR * D₁
  have pa : 0 < a := Nat.mul_pos pDR pD₁
  let P : MvPolynomial J E := MvPolynomial.C (a : E) * eval₂Hom (MvPolynomial.C.comp ι) q R
  have sub : R.support ⊆ T := fun e he => (simplexMem e u).mpr ((le_totalDegree he).trans deg)
  have ex : eval₂Hom (MvPolynomial.C.comp ι) q R = ∑ e ∈ T, MvPolynomial.C (ι (R.coeff e)) * Z e := by
    have ex' : R = ∑ e ∈ T, monomial e (R.coeff e) :=
      R.as_sum.trans (sum_subset sub fun e _ he => by rw [notMem_support_iff.mp he, map_zero])
    conv_lhs => rw [ex', map_sum]
    exact sum_congr rfl fun e _ => eval₂Hom_monomial _ _ _ _
  have coef : ∀ j, P.coeff j = ∑ e ∈ T, ι ((DR : E₀) * R.coeff e) * ((D₁ : E) * (Z e).coeff j) := by
    intro j
    simp only [P, ex]
    rw [coeff_C_mul, coeff_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [coeff_C_mul, map_mul, map_natCast]
    simp only [a, Nat.cast_mul]
    ring
  have int : ∀ j, IsIntegral ℤ (P.coeff j) := by
    intro j
    rw [coef]
    exact IsIntegral.sum _ fun e he => ((intR e he).map ι.toIntAlgHom).mul (int₁ e he j)
  have bound : ∀ j, house (P.coeff j) ≤ A * exp ((n + 1) * (e₀ * h)) := by
    intro j
    refine house_le_of (mul_nonneg pA0 (exp_pos _).le) fun σ => ?_
    rw [coef, map_sum]
    calc ‖∑ e ∈ T, σ (ι ((DR : E₀) * R.coeff e) * ((D₁ : E) * (Z e).coeff j))‖
        ≤ ∑ e ∈ T, ‖σ (ι ((DR : E₀) * R.coeff e) * ((D₁ : E) * (Z e).coeff j))‖ := norm_sum_le _ _
      _ ≤ ∑ _e ∈ T, exp ((n + 1) * (e₀ * h)) * W := by
          refine sum_le_sum fun e he => ?_
          rw [map_mul, norm_mul]
          refine mul_le_mul ?_ (hW e he j σ) (norm_nonneg _) (exp_pos _).le
          change ‖(σ.comp ι) ((DR : E₀) * R.coeff e)‖ ≤ _
          rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, add_mul, one_mul, exp_add]
          exact mul_le_mul bDR ((embedding_le_mulHeight₁ _ _).trans (coeff_height R e))
            (norm_nonneg _) (exp_pos _).le
      _ ≤ A * exp ((n + 1) * (e₀ * h)) := by
          rw [sum_const, nsmul_eq_mul]
          have := (exp_pos ((n + 1) * (e₀ * h))).le
          simp only [A, n]
          nlinarith
  let c (j : J →₀ ℕ) : 𝓞 E := ⟨P.coeff j, int j⟩
  let R₀ : MvPolynomial J (𝓞 E) := ∑ j ∈ P.support, monomial j (c j)
  have mapR : MvPolynomial.map (algebraMap (𝓞 E) E) R₀ = P := by
    simp only [R₀, map_sum, map_monomial]
    exact P.support_sum_monomial_coeff
  refine ⟨a, R₀, pa, mapR, ?_, ?_⟩
  · have e1 : Real.log a = Real.log DR + Real.log D₁ := by
      simp only [a, Nat.cast_mul]
      exact Real.log_mul (by exact_mod_cast pDR.ne') (by exact_mod_cast pD₁.ne')
    have e2 := Real.log_le_log (by exact_mod_cast pDR) bDR
    rw [log_exp] at e2
    rw [e1]
    nlinarith [mul_nonneg lA ph, mul_nonneg lD ph, mul_nonneg pe₀ ph,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pe₀]
  · have b : ∀ m, house ((R₀.coeff m : 𝓞 E) : E) ≤ A * exp ((n + 1) * (e₀ * h)) := by
      intro m
      have : ((R₀.coeff m : 𝓞 E) : E) = P.coeff m := by
        rw [← mapR, coeff_map]
      rw [this]
      exact bound m
    refine (ell_le (mul_nonneg pA0 (exp_pos _).le) b).trans ?_
    exact numeric_ell pA0 (Nat.cast_nonneg _) pe₀ ph lD

end
end CandidateI.Thin.Final
