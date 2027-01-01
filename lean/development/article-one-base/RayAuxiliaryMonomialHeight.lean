import RayMonomialMatrix
import RayAuxiliaryIntegralEvaluation

/-! Integer polynomials in the entries of the original block matrix
give the finite monomial representation and preserve height bounds. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

private theorem polynomialCoeffDegree_mul {S T : Type}
    (P Q : MvPolynomial S (MvPolynomial T ℤ)) (D E : ℕ)
    (boundP : ∀ a, (P.coeff a).totalDegree ≤ D)
    (boundQ : ∀ a, (Q.coeff a).totalDegree ≤ E) (a : S →₀ ℕ) :
    ((P*Q).coeff a).totalDegree ≤ D + E := by
  classical
  rw [coeff_mul]
  apply totalDegree_finsetSum_le
  intro b _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (boundP b.1) (boundQ b.2))

private theorem polynomialCoeffDegree_pow {S T : Type}
    (P : MvPolynomial S (MvPolynomial T ℤ)) (D n : ℕ)
    (boundP : ∀ a, (P.coeff a).totalDegree ≤ D) :
    ∀ a, ((P^n).coeff a).totalDegree ≤ n*D := by
  classical
  induction n with
  | zero =>
    intro a
    by_cases zero : a = 0 <;> simp [pow_zero, coeff_one, zero, eq_comm]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact polynomialCoeffDegree_mul _ _ _ _ ih boundP

/-- Each entry of the finite monomial action has an integer
polynomial formula, with degree bounded by the total exponent of
the source monomial. It applies to the actual forward matrix. -/
theorem rayMonomialMatrix_entryPolynomial {S M : Type} [Fintype S] [AddCommMonoid M]
    (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)]
    [DecidableEq (RayGradeMonomials w d)] (a b : RayGradeMonomials w d) :
    ∃ P : MvPolynomial (S × S) ℤ, P.totalDegree ≤ a.val.sum (fun _ n => n) ∧
      ∀ {L : Type} [CommRing L] (B : Matrix S S L) (hB : RayWeightPreserving w B),
        rayMonomialMatrix w d B hB a b = eval₂ (Int.castRingHom L) (fun ij => B ij.1 ij.2) P := by
  classical
  let U : Matrix S S (MvPolynomial (S × S) ℤ) := fun i j =>
    if w i = w j then X (i,j) else 0
  have preserve : RayWeightPreserving w U := fun i j ne => if_neg ne
  let P := rayMonomialMatrix w d U preserve a b
  refine ⟨P, ?_, ?_⟩
  · have linear (i : S) (e : S →₀ ℕ) :
        ((rayMatrixSubstitution U (X i)).coeff e).totalDegree ≤ 1 := by
      rw [rayMatrixSubstitution_X]
      simp only [coeff_sum, coeff_C_mul]
      apply totalDegree_finsetSum_le
      intro j _
      by_cases eq : w i = w j
      · change ((if w i = w j then X (i,j) else 0) * (X j).coeff e :
          MvPolynomial (S × S) ℤ).totalDegree ≤ 1
        rw [if_pos eq]
        by_cases exponent : Finsupp.single j 1 = e
        · simp [coeff_X, exponent]
        · simp [coeff_X, exponent]
      · simp [U, eq]
    have product (s : Finset S) (e : S →₀ ℕ) :
        ((∏ i ∈ s, (rayMatrixSubstitution U (X i)) ^ a.val i).coeff e).totalDegree ≤
          ∑ i ∈ s, a.val i := by
      induction s using Finset.induction_on generalizing e with
      | empty =>
        by_cases zero : e = 0 <;> simp [coeff_one, zero, eq_comm]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        apply polynomialCoeffDegree_mul
        · simpa only [mul_one] using polynomialCoeffDegree_pow
            (rayMatrixSubstitution U (X i)) 1 (a.val i) (linear i)
        · exact ih
    rw [show P = _ from rayMonomialMatrix_entry w d U preserve a b, monomial_eq]
    simpa only [map_one, C_1, one_mul, Finsupp.prod, map_prod, map_pow, Finsupp.sum] using
      product a.val.support b.val
  · intro L _ B hB
    let evalB := eval₂Hom (Int.castRingHom L) (fun ij : S × S => B ij.1 ij.2)
    have image : U.map evalB = B := by
      ext i j
      change evalB (if w i = w j then X (i,j) else 0) = B i j
      by_cases eq : w i = w j
      · simp [eq, evalB]
      · simp [eq, hB i j eq]
    have mapped := rayMonomialMatrix_map w d U preserve evalB
    have read (V W : Matrix S S L) (hV : RayWeightPreserving w V)
        (hW : RayWeightPreserving w W) (same : V = W) :
        rayMonomialMatrix w d V hV a b = rayMonomialMatrix w d W hW a b := by
      subst W
      rfl
    exact ((congrArg (fun N => N a b) mapped).trans (read _ _ _ _ image)).symm

/-- Applying the finite monomial representation to a matrix with
simultaneously cleared entries retains an integral clearing and
raises the height bound by a fixed power. The formula is uniform
in the matrix and its denominator. -/
theorem rayMonomialMatrix_height {S M L : Type} [Field L] [CharZero L] [Fintype S]
    [AddCommMonoid M] (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)]
    [DecidableEq (RayGradeMonomials w d)] (H : ℕ)
    (degree : ∀ a : RayGradeMonomials w d, a.val.sum (fun _ n => n) ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Matrix S S L) (hB : RayWeightPreserving w B) (D : L),
      IsIntegral ℤ D → (∀ i j, IsIntegral ℤ (D * B i j)) →
      (∀ a b, IsIntegral ℤ (D^H * rayMonomialMatrix w d B hB a b)) ∧
      ∀ σ : L →+* ℂ, ∀ A : ℝ, 0 ≤ A →
        ‖σ D‖ ≤ A → (∀ i j, ‖σ (D * B i j)‖ ≤ A) →
        ∀ a b, ‖σ (D^H * rayMonomialMatrix w d B hB a b)‖ ≤ C * A^H := by
  classical
  choose P order value using fun a b => rayMonomialMatrix_entryPolynomial w d a b
  let F (u : RayGradeMonomials w d × RayGradeMonomials w d) := P u.1 u.2
  let cost (u : RayGradeMonomials w d × RayGradeMonomials w d) :=
    ∑ e ∈ (F u).support, ‖(((F u).coeff e : ℤ) : ℂ)‖
  let C := 1 + ∑ u, cost u
  have nonneg (u : RayGradeMonomials w d × RayGradeMonomials w d) : 0 ≤ cost u :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have bound (u : RayGradeMonomials w d × RayGradeMonomials w d) : cost u ≤ C :=
    (Finset.single_le_sum (f := cost) (fun j _ => nonneg j) (Finset.mem_univ _)).trans
      (by dsimp [C]; linarith)
  have total : 0 ≤ ∑ u, cost u := Finset.sum_nonneg fun j _ => nonneg j
  refine ⟨C, by dsimp [C]; linarith,
    fun B hB D integral scaled => ⟨?_, ?_⟩⟩
  · intro a b
    let Q := MvPolynomial.map (Int.castRingHom L) (P a b)
    have qdeg : Q.totalDegree ≤ H := by
      rw [totalDegree, Finset.sup_le_iff]
      intro e he
      exact (le_totalDegree ((support_map_subset _ _) he)).trans ((order a b).trans (degree a))
    have eval : rayMonomialMatrix w d B hB a b = MvPolynomial.eval (fun ij => B ij.1 ij.2) Q := by
      rw [value a b, eval_map]
    rw [eval]
    simpa only [one_mul] using rayClearedMvPolynomial_integral Q (fun ij => B ij.1 ij.2)
      D 1 H qdeg integral (fun ij => scaled ij.1 ij.2)
      (fun e => by
        rw [one_mul, show Q.coeff e = (Int.castRingHom L) ((P a b).coeff e) from coeff_map _ _ _]
        exact isIntegral_intCast _)
  · intro σ A hA dNorm scaledNorm a b
    let Q := MvPolynomial.map (Int.castRingHom L) (P a b)
    have qdeg : Q.totalDegree ≤ H := by
      rw [totalDegree, Finset.sup_le_iff]
      intro e he
      exact (le_totalDegree ((support_map_subset _ _) he)).trans ((order a b).trans (degree a))
    have eval : rayMonomialMatrix w d B hB a b = MvPolynomial.eval (fun ij => B ij.1 ij.2) Q := by
      rw [value a b, eval_map]
    rw [eval]
    have h := rayClearedMvPolynomial_norm Q (fun ij => B ij.1 ij.2) D 1 H qdeg
      σ hA dNorm (fun ij => scaledNorm ij.1 ij.2)
    have compare : (∑ e ∈ Q.support, ‖σ (Q.coeff e)‖) ≤ cost (a,b) := by
      change (∑ e ∈ Q.support, ‖σ (Q.coeff e)‖) ≤ ∑ e ∈ (P a b).support, ‖(((P a b).coeff e : ℤ) : ℂ)‖
      have inside := support_map_subset (Int.castRingHom L) (P a b)
      calc
        _ = ∑ e ∈ Q.support, ‖(((P a b).coeff e : ℤ) : ℂ)‖ := by
          apply Finset.sum_congr rfl
          intro e _
          rw [show Q.coeff e = (Int.castRingHom L) ((P a b).coeff e) from coeff_map _ _ _]
          exact congrArg norm (map_intCast σ _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inside fun _ _ _ => norm_nonneg _
    simp only [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (compare.trans (bound (a,b))) (pow_nonneg hA _))

end ArticleI.Manuscript
