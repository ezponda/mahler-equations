import WindowSignedReading
import WindowFilterTaylorBounds

/-! Uniform bounds for the polar polynomial of the signed window.
Only the finitely many local row entries vary with the radius. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} [Fintype I] {g : X ⊕ Y → Series}
variable (e : ∀ j, WindowFactorExpansion (g j))

theorem polarBoundFromRows {S : Alphabet} (sol : ∀ j, SolutionOn S (g j))
    (z : X ⊕ Y → ℂ) (P₀ : MvPolynomial (X ⊕ Y) ℚ) (r : ℕ) :
    ∃ k : ℕ, ∀ {positions : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
      (w N : ℕ), 2 ≤ w → ∀ (s : SlotSpec I π positions),
      (∀ m : P₀.support, ∀ j : I, ∀ i : MixedCopy m.val,
        ‖embed (rowEntry (e := e) (N := N) (H := H) (P := P) s j i)‖ ≤ (w:ℝ)^r) →
      let A := windowPolarPolynomial (H := H) (P := P) e s P₀ N
      TaylorBound (MvPolynomial.aeval g A) ((w:ℝ)^k) k ∧ ‖MvPolynomial.aeval z A‖ ≤ (w:ℝ)^k := by
  classical
  have grow (m : P₀.support) := polynomialTaylorBound sol (rayMonomial m.val)
  choose C nn d bound using grow
  let k₁ := ∑ m : P₀.support, d m
  let mass (m : P₀.support) :=
    ‖embed (algebraMap ℚ K (P₀.coeff m.val))‖ *
      (Fintype.card (I ≃ MixedCopy m.val):ℝ)
  let C₀ := ∑ m : P₀.support, mass m * (C m + ‖MvPolynomial.aeval z (rayMonomial m.val)‖)
  obtain ⟨k₂,hk₂⟩ := pow_unbounded_of_one_lt C₀ (by norm_num : (1:ℝ) < 2)
  let k := k₁+k₂+r*Fintype.card I
  refine ⟨k,?_⟩
  intro positions H P w N hw s entries A
  have w2 : (2:ℝ) ≤ w := by exact_mod_cast hw
  have w1 := (by norm_num : (1:ℝ) ≤ 2).trans w2
  have cost : C₀ ≤ (w:ℝ)^k₂ := hk₂.le.trans (pow_le_pow_left₀ (by norm_num) w2 _)
  have size (m : P₀.support) :
      ‖embed (polarizedMonomial (e := e) (m := m.val) (N := N) (H := H) (P := P) s)‖ ≤
        (Fintype.card (I ≃ MixedCopy m.val):ℝ)*(w:ℝ)^(r*Fintype.card I) := by
    rw [polarizedMonomial,map_sum]
    refine (norm_sum_le _ _).trans ?_
    have term (σ : I ≃ MixedCopy m.val) :
        ‖embed (∏ j, rowEntry (e := e) (N := N) (H := H) (P := P) s j (σ j))‖ ≤
          (w:ℝ)^(r*Fintype.card I) := by
      rw [map_prod,norm_prod,pow_mul]
      exact (prod_le_prod₀ (f := fun j => ‖embed (rowEntry (e := e) (N := N) (H := H) (P := P) s j (σ j))‖)
        (g := fun _j : I => (w:ℝ)^r) (fun _ _ => norm_nonneg _) (fun j _ => entries m j (σ j))).trans_eq
        (by simp)
    exact (sum_le_sum (fun σ _ => term σ)).trans_eq (by simp [nsmul_eq_mul])
  have coeff (m : P₀.support) :
      ‖embed (algebraMap ℚ K (P₀.coeff m.val) *
        polarizedMonomial (e := e) (m := m.val) (N := N) (H := H) (P := P) s)‖ ≤
        mass m*(w:ℝ)^(r*Fintype.card I) := by
    rw [map_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left (size m) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have fixed (m : P₀.support) (n : ℕ) :
      ‖component (MvPolynomial.aeval g (rayMonomial m.val)) n‖ ≤ C m*((n:ℝ)+1)^k := by
    have dCap : d m ≤ k := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ m)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact TaylorBound.raise (bound m) le_rfl dCap (nn m) n
  have scalarCost : C₀*(w:ℝ)^(r*Fintype.card I) ≤ (w:ℝ)^k := by
    refine (mul_le_mul_of_nonneg_right cost (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ w1 (by unfold k; omega)
  constructor
  · intro n
    change ‖embed (PowerSeries.coeff n (MvPolynomial.aeval g A))‖ ≤ _
    rw [windowPolarPolynomial_read,map_sum]
    refine (norm_sum_le _ _).trans ?_
    have read (m : P₀.support) :
        ‖embed (algebraMap ℚ K (P₀.coeff m.val) *
          polarizedMonomial (e := e) (m := m.val) (N := N) (H := H) (P := P) s *
          PowerSeries.coeff n (MvPolynomial.aeval g (rayMonomial m.val)))‖ ≤
          mass m * (C m + ‖MvPolynomial.aeval z (rayMonomial m.val)‖) *
            ((w:ℝ)^(r*Fintype.card I)*((n:ℝ)+1)^k) := by
      rw [map_mul,norm_mul]
      have h := (fixed m n).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (norm_nonneg (MvPolynomial.aeval z (rayMonomial m.val)))) (by positivity))
      exact (mul_le_mul (coeff m) h (norm_nonneg _)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (by positivity))).trans_eq (by ring)
    refine (sum_le_sum (fun m _ => read m)).trans ?_
    rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right scalarCost (by positivity)
  · unfold A windowPolarPolynomial
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have read (m : P₀.support) :
        ‖MvPolynomial.aeval z ((algebraMap ℚ K (P₀.coeff m.val) *
          polarizedMonomial (e := e) (m := m.val) (N := N) (H := H) (P := P) s) • rayMonomial m.val)‖ ≤
          mass m * (C m + ‖MvPolynomial.aeval z (rayMonomial m.val)‖) *
            (w:ℝ)^(r*Fintype.card I) := by
      rw [map_smul,Algebra.smul_def,norm_mul]
      exact (mul_le_mul (coeff m) (le_add_of_nonneg_left (nn m)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (by positivity))).trans_eq (by ring)
    refine (sum_le_sum (fun m _ => read m)).trans ?_
    rw [← sum_mul]
    exact scalarCost

end ArticleI.Manuscript.WindowRawArrays
