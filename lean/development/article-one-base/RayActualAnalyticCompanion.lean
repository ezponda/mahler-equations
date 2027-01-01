import RayAnalytic
import RayAuxiliaryMatrixGrowth
import RayAuxiliaryMonomialHeight
import Mathlib.Analysis.Normed.Group.Bounded

/-! The homogeneous companion equation and its matrix bounds on a
complex polydisc, before restricting to an arithmetic orbit. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

private theorem rayPolynomial_evalSum (P : Polynomial K) (z : ℂ) :
    HasSum (term (P : Series) z) (P.eval₂ embed z) := by
  have off (n : ℕ) (hn : n ∉ P.support) : term (P : Series) z n = 0 := by
    simp [term, Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn]
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simpa only [term, Polynomial.coeff_coe] using hasSum_sum_of_ne_finset_zero off

/-- Rational forcing has its prescribed fraction value throughout
the disc whenever the chosen denominator is nonzero there. -/
theorem rayAnalyticSum_rational {R : Series} (conv : Converges R) (N D : Polynomial K)
    (representation : Represents R N D) (z : ℂ) (inside : ‖z‖ < 1)
    (regular : D.eval₂ embed z ≠ 0) :
    rayAnalyticSum R z = N.eval₂ embed z / D.eval₂ embed z := by
  have total := productSum (rayPolynomial_evalSum D z) (conv z inside).of_norm.hasSum
  rw [representation.2] at total
  have identity := total.unique (rayPolynomial_evalSum N z)
  apply (eq_div_iff regular).2
  rw [mul_comm]
  exact identity

noncomputable def rayAnalyticCompanionStep {J : Type} (R : J → Series)
    (A : Matrix J J K) (z : ℂ) : Matrix (Option J) (Option J) ℂ
  | none, none => 1
  | none, some _ => 0
  | some i, none => rayAnalyticSum (R i) z
  | some i, some j => embed (A i j)

noncomputable def rayAnalyticCompanionVector {J : Type} (x : J → Series) (z : ℂ) :
    Option J → ℂ := fun i => i.elim 1 (fun j => rayAnalyticSum (x j) z)

theorem rayAnalyticCompanionEquation {J : Type} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x R : J → Series) (A : Matrix J J K) (conv : ∀ i, Converges (x i))
    (convR : ∀ i, Converges (R i))
    (equations : ∀ i, x i = R i + ∑ j, A i j • V q (x j))
    (z : ℂ) (inside : ‖z‖ < 1) :
    rayAnalyticCompanionVector x z =
      (rayAnalyticCompanionStep R A z).mulVec (rayAnalyticCompanionVector x (z^q)) := by
  have inside' : ‖z^q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) inside hq.ne'
  have value (j : J) : HasSum (term (V q (x j)) z) (rayAnalyticSum (x j) (z^q)) :=
    (Vsum hq).2 ((conv j _ inside').of_norm.hasSum)
  funext j
  cases j with
  | none => simp [rayAnalyticCompanionStep, rayAnalyticCompanionVector, Matrix.mulVec,
      dotProduct, Fintype.sum_option]
  | some i =>
    have lin := hasSum_sum (s := Finset.univ) fun j _ => (value j).mul_left (embed (A i j))
    have rhs : HasSum (term (R i + ∑ j, A i j • V q (x j)) z)
        (rayAnalyticSum (R i) z + ∑ j, embed (A i j) * rayAnalyticSum (x j) (z^q)) := by
      have total := ((convR i z inside).of_norm.hasSum).add lin
      have same : term (R i + ∑ j, A i j • V q (x j)) z =
          fun n => term (R i) z n + ∑ j, embed (A i j) * term (V q (x j)) z n := by
        funext n
        simp [term, PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, Finset.sum_mul, add_mul, mul_assoc]
      rw [same]
      exact total
    have read := ((conv i z inside).of_norm.hasSum).unique (equations i ▸ rhs)
    simpa [rayAnalyticCompanionStep, rayAnalyticCompanionVector, Matrix.mulVec, dotProduct,
      Fintype.sum_option, rayAnalyticSum] using read

noncomputable def rayAnalyticCompanionIterate {J : Type} [Fintype J] [DecidableEq J]
    (q : ℕ) (R : J → Series) (A : Matrix J J K) (z : ℂ) :
    ℕ → Matrix (Option J) (Option J) ℂ :=
  Nat.rec 1 (fun n B => B * rayAnalyticCompanionStep R A (z^(q^n)))

theorem rayAnalyticCompanionIterate_value {J : Type} [Fintype J] [DecidableEq J] {q : ℕ} (hq : 0 < q)
    (x R : J → Series) (A : Matrix J J K) (conv : ∀ i, Converges (x i))
    (convR : ∀ i, Converges (R i))
    (equations : ∀ i, x i = R i + ∑ j, A i j • V q (x j))
    (z : ℂ) (inside : ‖z‖ < 1) (n : ℕ) :
    rayAnalyticCompanionVector x z =
      (rayAnalyticCompanionIterate q R A z n).mulVec (rayAnalyticCompanionVector x (z^(q^n))) := by
  induction n with
  | zero => simp [rayAnalyticCompanionIterate]
  | succ n ih =>
    have zn : ‖z^(q^n)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) inside (pow_ne_zero _ hq.ne')
    have step := rayAnalyticCompanionEquation hq x R A conv convR equations (z^(q^n)) zn
    rw [← pow_mul, ← pow_succ] at step
    change _ = (rayAnalyticCompanionIterate q R A z n *
      rayAnalyticCompanionStep R A (z^(q^n))).mulVec _
    rw [← Matrix.mulVec_mulVec, ← step]
    exact ih

theorem rayAnalyticCompanionIterate_closedDisc {J : Type} [Fintype J] [DecidableEq J]
    (q : ℕ) (hq : 0 < q) (R : J → Series) (A : Matrix J J K)
    (convR : ∀ i, Converges (R i)) {ρ : ℝ} (small : ρ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ∀ n i j,
      ‖rayAnalyticCompanionIterate q R A z n i j‖ ≤ C^n := by
  classical
  have analytic i : ContinuousOn (rayAnalyticSum (R i)) (Metric.closedBall (0 : ℂ) ρ) := by
    apply (rayAnalyticSum_analyticOnDisc (R i) (convR i)).continuousOn.mono
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans_lt small
  have step (i j : Option J) :
      ContinuousOn (fun z => rayAnalyticCompanionStep R A z i j) (Metric.closedBall (0 : ℂ) ρ) := by
    cases i <;> cases j
    · exact continuousOn_const
    · exact continuousOn_const
    · apply analytic
    · exact continuousOn_const
  choose m bound using fun ij : Option J × Option J => (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (step ij.1 ij.2)
  let a := 1 + ∑ ij, max 0 (m ij)
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun ij _ => le_max_left 0 (m ij)]
  have large (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) ρ) (i j : Option J) :
      ‖rayAnalyticCompanionStep R A z i j‖ ≤ a :=
    ((bound (i,j) z hz).trans (le_max_right _ _)).trans
      ((Finset.single_le_sum (f := fun ij => max 0 (m ij))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ _)).trans (by dsimp [a]; linarith))
  let C := (Fintype.card (Option J) : ℝ)*a
  have card : (1 : ℝ) ≤ Fintype.card (Option J) := by exact_mod_cast Fintype.card_pos
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le card ha
  refine ⟨C, hc, fun z inside n => ?_⟩
  have stay (n : ℕ) : z^(q^n) ∈ Metric.closedBall (0 : ℂ) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right] at inside ⊢
    rw [norm_pow]
    have h : ‖z‖ ^ (q^n) ≤ ‖z‖ := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (norm_nonneg z) (inside.trans small.le) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne'))
    exact h.trans inside
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [rayAnalyticCompanionIterate, Matrix.one_apply, h]
  | succ n ih =>
    intro i j
    change ‖(rayAnalyticCompanionIterate q R A z n * rayAnalyticCompanionStep R A (z^(q^n))) i j‖ ≤ _
    have h := rayScaledMatrixProduct_norm 1 1 (rayAnalyticCompanionIterate q R A z n)
      (rayAnalyticCompanionStep R A (z^(q^n))) (RingHom.id ℂ)
      (pow_nonneg (zero_le_one.trans hc) n) (fun u v => by simpa using ih u v)
      (fun u v => by simpa using large _ (stay n) u v) i j
    simpa [C, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

/-- The entry norms of the monomial representation grow by a fixed
power of the entry bound of its underlying block matrix. -/
theorem rayAnalyticMonomialMatrix_bound {S W : Type} [Fintype S] [AddCommMonoid W]
    (w : S → W) (d : W) [Fintype (RayGradeMonomials w d)]
    [DecidableEq (RayGradeMonomials w d)] (D : ℕ)
    (degree : ∀ a : RayGradeMonomials w d, a.val.sum (fun _ n => n) ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Matrix S S ℂ) (hB : RayWeightPreserving w B) (M : ℝ),
      1 ≤ M → (∀ i j, ‖B i j‖ ≤ M) →
      ∀ a b, ‖rayMonomialMatrix w d B hB a b‖ ≤ C*M^D := by
  classical
  choose P bound evaluate using fun a b => rayMonomialMatrix_entryPolynomial w d a b
  let G := RayGradeMonomials w d
  let T (u : G × G) := MvPolynomial.map (Int.castRingHom ℂ) (P u.1 u.2)
  let A (u : G × G) := ∑ m ∈ (T u).support, ‖(T u).coeff m‖
  let C := 1 + ∑ u, A u
  have pos (u : G × G) : 0 ≤ A u := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have total : 0 ≤ ∑ u, A u := Finset.sum_nonneg fun u _ => pos u
  refine ⟨C, by dsimp [C]; linarith, fun B hB M m1 norms a b => ?_⟩
  have within : (T (a,b)).totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro u hu
    exact (MvPolynomial.le_totalDegree ((MvPolynomial.support_map_subset _ _) hu)).trans
      ((bound a b).trans (degree a))
  have normEval := rayClearedMvPolynomial_norm (T (a,b)) (fun ij => B ij.1 ij.2)
    1 1 D within (RingHom.id ℂ) (zero_le_one.trans m1) (by simpa using m1)
    (fun ij => by simpa using norms ij.1 ij.2)
  have read : rayMonomialMatrix w d B hB a b = MvPolynomial.eval (fun ij => B ij.1 ij.2) (T (a,b)) := by
    rw [evaluate a b]
    change _ = MvPolynomial.eval (fun ij : S × S => B ij.1 ij.2)
      (MvPolynomial.map (Int.castRingHom ℂ) (P a b))
    rw [MvPolynomial.eval_map]
  have budget : A (a,b) ≤ C :=
    (Finset.single_le_sum (f := A) (fun u _ => pos u) (Finset.mem_univ _)).trans (by dsimp [C]; linarith)
  rw [read]
  exact (by simpa only [one_pow, one_mul, RingHom.id_apply] using normEval :
    ‖MvPolynomial.eval (fun ij => B ij.1 ij.2) (T (a,b))‖ ≤ A (a,b) * M^D).trans
      (mul_le_mul_of_nonneg_right budget (pow_nonneg (zero_le_one.trans m1) _))

end ArticleI.Manuscript
