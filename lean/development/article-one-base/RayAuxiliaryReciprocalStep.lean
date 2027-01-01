import RayAuxiliaryMatrixGrowth
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! One-step height costs for a rational matrix at reciprocal powers
of a fixed integer. Numerators and denominator use a common coefficient
clearing over the fixed number field. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayReciprocalPolynomial_scaled_norm {L : Type} [Field L] [CharZero L]
    (P : Polynomial L) (c : L) (b H : ℕ) (hb : 0 < b) (degree : P.natDegree ≤ H)
    (σ : L →+* ℂ) :
    ‖σ ((b : L)^H * (c * P.eval (b : L)⁻¹))‖ ≤
      (∑ j ∈ P.support, ‖σ (c * P.coeff j)‖) * (b : ℝ)^H := by
  classical
  let B : L := b
  have Bn : B ≠ 0 := by
    change (b : L) ≠ 0
    exact_mod_cast hb.ne'
  have expansion : B^H * (c * P.eval B⁻¹) =
      ∑ j ∈ P.support, B^(H-j) * (c * P.coeff j) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have le : j ≤ H := (Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hj)).trans degree
    have power : B^H * (B⁻¹)^j = B^(H-j) := by
      conv_lhs => rw [show H = H-j+j by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ Bn, one_pow, mul_one]
    rw [← power]
    ring
  change ‖σ (B^H * (c * P.eval B⁻¹))‖ ≤ _
  rw [expansion, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_mul, norm_mul, map_pow, norm_pow]
  have read : ‖σ B‖ = (b : ℝ) := by
    simp [B]
  rw [read, mul_comm ((b : ℝ)^(H-j))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hb) (Nat.sub_le _ _)) (norm_nonneg _)

/-- The single clearing at a depth applies to every matrix entry.
The bound is uniform over the embeddings and in the depth. -/
theorem rayReciprocalMatrixStep_clear {L U : Type} [Field L] [NumberField L] [Fintype U]
    (N : Matrix U U (Polynomial L)) (den : Polynomial L) (c : L) (hc : c ≠ 0)
    (b q H : ℕ) (hb : 2 ≤ b) (hq : 2 ≤ q)
    (nd : ∀ i j, (N i j).natDegree ≤ H) (dd : den.natDegree ≤ H)
    (intN : ∀ i j l, IsIntegral ℤ (c*(N i j).coeff l))
    (intD : ∀ l, IsIntegral ℤ (c*den.coeff l)) :
    let x (t : ℕ) := ((b^(q^t) : ℕ) : L)⁻¹
    let B (t : ℕ) : Matrix U U L := fun i j => (N i j).eval (x t) / den.eval (x t)
    (∀ t, den.eval (x t) ≠ 0) →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ clear : ℕ → L, ∀ t,
      clear t ≠ 0 ∧ IsIntegral ℤ (clear t) ∧ (∀ i j, IsIntegral ℤ (clear t * B t i j)) ∧
        ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (clear t)‖ ≤ C^(q^t) ∧
          ∀ i j, ‖σ (clear t * B t i j)‖ ≤ C^(q^t) := by
  classical
  dsimp only
  intro allowed
  let family (u : Option (U × U)) := u.elim den (fun ij => N ij.1 ij.2)
  let cost (σ : L →ₐ[ℚ] ℂ) (u : Option (U × U)) :=
    ∑ j ∈ (family u).support, ‖σ (c*(family u).coeff j)‖
  let A : ℝ := 1 + ∑ σ : L →ₐ[ℚ] ℂ, ∑ u, cost σ u
  have costs_nonneg σ u : 0 ≤ cost σ u := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : 1 ≤ A := by
    dsimp [A]
    have h : 0 ≤ ∑ σ : L →ₐ[ℚ] ℂ, ∑ u, cost σ u :=
      Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun u _ => costs_nonneg σ u
    linarith
  have bound σ (u : Option (U × U)) : cost σ u ≤ A := by
    refine ((Finset.single_le_sum (f := cost σ) (fun u _ => costs_nonneg σ u)
      (Finset.mem_univ _)).trans (Finset.single_le_sum (f := fun τ => ∑ j, cost τ j)
        (fun τ _ => Finset.sum_nonneg fun j _ => costs_nonneg τ j) (Finset.mem_univ σ))).trans ?_
    dsimp [A]
    linarith
  let C := A * (b : ℝ)^H
  have bR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hcR : 1 ≤ C := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ bR)
  let base (t : ℕ) := b^(q^t)
  let clear (t : ℕ) := (base t : L)^H * (c*den.eval (base t : L)⁻¹)
  refine ⟨C, hcR, clear, fun t => ?_⟩
  have bt : 0 < base t := pow_pos (by omega) _
  have denom : den.eval (base t : L)⁻¹ ≠ 0 := allowed t
  have exactClear (i j : U) :
      clear t * ((N i j).eval (base t : L)⁻¹ / den.eval (base t : L)⁻¹) =
        (base t : L)^H * (c * (N i j).eval (base t : L)⁻¹) := by
    dsimp [clear]
    calc
      _ = (base t : L)^H * (c *
          (((N i j).eval (base t : L)⁻¹ / den.eval (base t : L)⁻¹) * den.eval (base t : L)⁻¹)) := by
        ac_rfl
      _ = _ := by rw [div_mul_cancel₀ _ denom]
  have boundAt (σ : L →ₐ[ℚ] ℂ) (u : Option (U × U)) (degree : (family u).natDegree ≤ H) :
      ‖σ ((base t : L)^H * (c * (family u).eval (base t : L)⁻¹))‖ ≤ C^(q^t) := by
    refine (rayReciprocalPolynomial_scaled_norm _ _ _ _ bt degree σ.toRingHom).trans ?_
    change cost σ u * (base t : ℝ)^H ≤ _
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm, pow_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ((bound σ u).trans ?_) (pow_nonneg (pow_nonneg (zero_le_one.trans bR) _) _)
    calc
      A = A^1 := (pow_one _).symm
      _ ≤ A^(q^t) := pow_le_pow_right₀ hA (Nat.succ_le_of_lt (pow_pos (show 0 < q by omega) t))
  refine ⟨mul_ne_zero (pow_ne_zero _ (by exact_mod_cast bt.ne')) (mul_ne_zero hc denom),
    rayReciprocalPolynomial_integral _ _ _ bt.ne' _ dd intD, fun i j => ?_, fun σ => ?_⟩
  · rw [exactClear]
    exact rayReciprocalPolynomial_integral _ _ _ bt.ne' _ (nd i j) (intN i j)
  · refine ⟨boundAt σ none dd, fun i j => ?_⟩
    rw [exactClear]
    exact boundAt σ (some (i,j)) (nd i j)

/-- The numerators and denominator of a finite rational matrix
admit one nonzero integer clearing for all their coefficients. -/
theorem rayReciprocalMatrix_coefficientClearing {L U : Type} [Field L] [NumberField L] [Fintype U]
    (N : Matrix U U (Polynomial L)) (den : Polynomial L) (H : ℕ)
    (nd : ∀ i j, (N i j).natDegree ≤ H) (dd : den.natDegree ≤ H) :
    ∃ c : L, c ≠ 0 ∧
      (∀ i j l, IsIntegral ℤ (c * (N i j).coeff l)) ∧
      ∀ l, IsIntegral ℤ (c * den.coeff l) := by
  classical
  let _ : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let _ : Algebra.IsAlgebraic ℤ L := Algebra.IsAlgebraic.trans ℤ ℚ L
  let family (u : Option (U × U)) := u.elim den (fun ij => N ij.1 ij.2)
  let f (z : Option (U × U) × Fin (H+1)) := (family z.1).coeff z.2
  obtain ⟨z, hz, integrals⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image f)
  have intCoeff (u : Option (U × U)) (l : ℕ) (degree : (family u).natDegree ≤ H) :
      IsIntegral ℤ ((z : L) * (family u).coeff l) := by
    by_cases small : l ≤ H
    · have h := integrals (f (u,⟨l, Nat.lt_succ_of_le small⟩))
        (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
      rw [Algebra.smul_def] at h
      exact h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (degree.trans_lt (lt_of_not_ge small)), mul_zero]
      exact isIntegral_zero
  refine ⟨z, by exact_mod_cast hz, ?_, ?_⟩
  · intro i j l
    exact intCoeff (some (i,j)) l (nd i j)
  · intro l
    exact intCoeff none l dd

/-- The cocycle of a rational matrix at reciprocal powers has a
common nonzero integral clearing at every depth. One exponential
constant controls the clearing and all cleared conjugates. -/
theorem rayReciprocalMatrixIterate_clear {L U : Type} [Field L] [NumberField L] [Fintype U]
    [DecidableEq U] [Nonempty U] (N : Matrix U U (Polynomial L)) (den : Polynomial L)
    (b q H : ℕ) (hb : 2 ≤ b) (hq : 2 ≤ q)
    (nd : ∀ i j, (N i j).natDegree ≤ H) (dd : den.natDegree ≤ H)
    (M : ℕ → Matrix U U L) (initial : M 0 = 1) :
    let x (t : ℕ) := ((b^(q^t) : ℕ) : L)⁻¹
    let B (t : ℕ) : Matrix U U L := fun i j => (N i j).eval (x t) / den.eval (x t)
    (∀ t, den.eval (x t) ≠ 0) →
    (∀ t, M (t+1) = M t * B t) →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ clear : ℕ → L, ∀ t,
      clear t ≠ 0 ∧ IsIntegral ℤ (clear t) ∧ (∀ i j, IsIntegral ℤ (clear t * M t i j)) ∧
        ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (clear t)‖ ≤ C^(q^t) ∧
          ∀ i j, ‖σ (clear t * M t i j)‖ ≤ C^(q^t) := by
  dsimp only
  intro allowed step
  obtain ⟨c, hc, intN, intD⟩ := rayReciprocalMatrix_coefficientClearing N den H nd dd
  obtain ⟨A, hA, D, steps⟩ := rayReciprocalMatrixStep_clear N den c hc b q H hb hq nd dd intN intD allowed
  let C := (Fintype.card U : ℝ)*A
  have card : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le card hA
  have compare : A ≤ C := by
    exact le_mul_of_one_le_left (zero_le_one.trans hA) card
  let clear (t : ℕ) := ∏ j ∈ Finset.range t, D j
  have weight (t : ℕ) : (∑ j ∈ Finset.range t, q^j) ≤ q^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, pow_succ]
      exact (Nat.add_le_add_right ih _).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hq)
  have matricesIntegral (t : ℕ) : ∀ i j, IsIntegral ℤ (clear t * M t i j) := by
    induction t with
    | zero =>
      intro i j
      rw [initial]
      by_cases h : i = j <;> simp [clear, Matrix.one_apply, h, isIntegral_one, isIntegral_zero]
    | succ t ih =>
      intro i j
      change IsIntegral ℤ ((∏ j ∈ Finset.range (t+1), D j) * M (t+1) i j)
      rw [Finset.prod_range_succ, step]
      exact rayScaledMatrixProduct_integral _ _ _ _ ih (steps t).2.2.1 i j
  refine ⟨C, hC, clear, fun t => ⟨?_, ?_, matricesIntegral t, ?_⟩⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => (steps j).1
  · exact IsIntegral.prod _ fun j _ => (steps j).2.1
  · intro σ
    constructor
    · change ‖σ (∏ j ∈ Finset.range t, D j)‖ ≤ _
      rw [map_prod, norm_prod]
      calc
        _ ≤ ∏ j ∈ Finset.range t, A^(q^j) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ((steps j).2.2.2 σ).1)
        _ ≤ A^(q^t) := by rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hA (weight t)
        _ ≤ C^(q^t) := pow_le_pow_left₀ (zero_le_one.trans hA) compare _
    · intro i j
      exact (rayScaledMatrixIterate_geometric_norm q hq D M _ σ.toRingHom A hA initial step
        (fun t => (steps t).2.2.1) (fun t => ((steps t).2.2.2 σ).2) t i j).2

end ArticleI.Manuscript
