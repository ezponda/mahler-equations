import CandidateII.Joint.FailingTests
import CandidateII.Bridge.Corollaries
import Core.Jets181

/-!
# Tools for the families that fail one residual test

Article II, Section 5.4 (`sec:tests`). Used in `CandidateII.Joint.FailingTestsValues`.

* `independent_of_triangular`: affine combinations of independent elements with a triangular matrix are independent.
* `solves_iff`, `vanish_iff`: the functional equations of `II106.solves` for data with integer coefficients.
* `sumAt`, `Converges` and rules for the values of the derivatives.
* `BaseIndependence Ω`: the Main Theorem for the four inputs `z, z², z⁴, z⁶`, at one absolute value;
  `base_complex`, `base_finite` prove it for infinite and finite places.

`base_complex` and `base_finite` use the commutative algebra of OpenAI's library through Theorem A.1. No other
external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Failing
open II105 II106 II177 PowerSeries

local instance primeThree' : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section Algebra
open MvPolynomial

/-- If `x` is algebraically independent over a field and `y_k = b_k + ∑_i T_{ki} x_i`, where for a suitable injection
`e` and rank `ρ` the matrix is triangular with nonzero diagonal, then `y` is algebraically independent. -/
theorem independent_of_triangular {K A ι κ : Type} [Field K] [CommRing A] [Algebra K A] {x : ι → A}
    (hx : AlgebraicIndependent K x) (y : κ → A) (e : κ → ι) (ρ : κ → ℕ) (b : κ → K) (T : κ → ι →₀ K)
    (diag : ∀ k, T k (e k) ≠ 0) (low : ∀ k k', T k' (e k) ≠ 0 → k' = k ∨ ρ k < ρ k')
    (hy : ∀ k, y k = algebraMap K A (b k) + Finsupp.linearCombination K x (T k)) :
    AlgebraicIndependent K y := by
  classical
  have li : LinearIndependent K T := by
    rw [linearIndependent_iff']
    intro s g hs
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0, hg0⟩ := hne
    obtain ⟨k, hk, top⟩ := Finset.exists_max_image (s.filter fun i => g i ≠ 0) ρ
      ⟨i0, Finset.mem_filter.mpr ⟨hi0, hg0⟩⟩
    obtain ⟨hks, hgk⟩ := Finset.mem_filter.mp hk
    have h := congrArg (fun v : ι →₀ K => v (e k)) hs
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h
    rw [Finset.sum_eq_single k] at h
    · exact mul_ne_zero hgk (diag k) h
    · intro i hi hik
      by_contra hm
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hm
      have h3 := (low k i h2).resolve_left hik
      exact (top i (Finset.mem_filter.mpr ⟨hi, h1⟩)).not_gt h3
    · intro h1
      exact absurd hks h1
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K T).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp li)
  have hgT (k : κ) : g (T k) = Finsupp.single k 1 := by
    have h := LinearMap.congr_fun hg (Finsupp.single k 1)
    simpa using h
  let lin : (ι →₀ K) →ₗ[K] MvPolynomial ι K := Finsupp.linearCombination K MvPolynomial.X
  let lam : (κ →₀ K) →ₗ[K] MvPolynomial κ K := Finsupp.linearCombination K fun k => MvPolynomial.X k - MvPolynomial.C (b k)
  let φ : MvPolynomial κ K →ₐ[K] MvPolynomial ι K := aeval fun k => MvPolynomial.C (b k) + lin (T k)
  let ψ : MvPolynomial ι K →ₐ[K] MvPolynomial κ K := aeval fun i => lam (g (Finsupp.single i 1))
  have hψ (v : ι →₀ K) : ψ (lin v) = lam (g v) := by
    have h : ψ.toLinearMap ∘ₗ lin = lam ∘ₗ g := by
      apply Finsupp.lhom_ext'
      intro i
      apply LinearMap.ext_ring
      simp [lin, ψ]
    exact LinearMap.congr_fun h v
  have hψφ : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro k
    have h1 : φ (MvPolynomial.X k) = MvPolynomial.C (b k) + lin (T k) := aeval_X _ _
    have h2 : ψ (MvPolynomial.C (b k)) = MvPolynomial.C (b k) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    rw [AlgHom.comp_apply, h1, map_add, h2, hψ, hgT, AlgHom.id_apply]
    simp [lam]
  have inj : Function.Injective φ := by
    intro P Q h
    have h1 := congrArg ψ h
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hψφ] at h1
    exact h1
  have fac : (aeval y : MvPolynomial κ K →ₐ[K] A) = (aeval x).comp φ := by
    apply MvPolynomial.algHom_ext
    intro k
    have h1 : φ (MvPolynomial.X k) = MvPolynomial.C (b k) + lin (T k) := aeval_X _ _
    have h2 (v : ι →₀ K) : aeval x (lin v) = Finsupp.linearCombination K x v := by
      have h : (aeval x : MvPolynomial ι K →ₐ[K] A).toLinearMap ∘ₗ lin = Finsupp.linearCombination K x := by
        apply Finsupp.lhom_ext'
        intro i
        apply LinearMap.ext_ring
        simp [lin]
      exact LinearMap.congr_fun h v
    rw [AlgHom.comp_apply, h1, map_add, h2, aeval_X, hy, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hx' : Function.Injective (aeval x : MvPolynomial ι K →ₐ[K] A) := hx
  rw [algebraicIndependent_iff_injective_aeval, fac]
  exact hx'.comp inj

/-- Inversion of a triangular system over a field, with the shape of the inverse. -/
theorem invert_triangular {K A : Type} [Field K] [CommRing A] [Algebra K A] (x y : ℕ → A) (a : ℕ → ℕ → K)
    (ha : ∀ j, a j j ≠ 0)
    (h : ∀ j, x j = ∑ i ∈ Finset.range (j + 1), algebraMap K A (a j i) * y i) :
    ∀ j, ∃ T : ℕ →₀ K, T j ≠ 0 ∧ (∀ i, j < i → T i = 0) ∧ y j = Finsupp.linearCombination K x T := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  choose T h1 h2 h3 using ih
  let T' : ℕ → ℕ →₀ K := fun i => if hi : i < j then T i hi else 0
  have e1 (i) (hi : i < j) : T' i = T i hi := dite_eq_left hi
  let U : ℕ →₀ K := (a j j)⁻¹ • (Finsupp.single j 1 - ∑ i ∈ Finset.range j, a j i • T' i)
  have zero (n : ℕ) (hn : j ≤ n) : (∑ i ∈ Finset.range j, a j i • T' i) n = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Finsupp.smul_apply, e1 i hi', h2 i hi' n (by omega), smul_zero]
  refine ⟨U, ?_, ?_, ?_⟩
  · simp only [U, Finsupp.smul_apply, Finsupp.sub_apply, zero j le_rfl, Finsupp.single_eq_same, sub_zero,
      smul_eq_mul, mul_one]
    exact inv_ne_zero (ha j)
  · intro i hi
    simp only [U, Finsupp.smul_apply, Finsupp.sub_apply, zero i hi.le, Finsupp.single_eq_of_ne hi.ne',
      sub_zero, smul_zero]
  · have h4 := h j
    rw [Finset.sum_range_succ] at h4
    have h5 : ∑ i ∈ Finset.range j, algebraMap K A (a j i) * y i =
        Finsupp.linearCombination K x (∑ i ∈ Finset.range j, a j i • T' i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [map_smul, e1 i hi', ← h3 i hi', Algebra.smul_def]
    have h6 : algebraMap K A (a j j)⁻¹ * algebraMap K A (a j j) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (ha j), map_one]
    simp only [U, map_smul, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [← h5, h4, add_sub_cancel_left, Algebra.smul_def, ← mul_assoc, h6, one_mul]

end Algebra

section Germs
variable {K : Type} [Field K] [CharZero K]

/-- An integral polynomial in `z` as a series in `z` and the two parameters. -/
def coef (K : Type) [Field K] : Polynomial ℤ →+* Germ K :=
  (C : PowerSeries (PowerSeries K) →+* Germ K).comp
    ((C : PowerSeries K →+* PowerSeries (PowerSeries K)).comp
      ((Polynomial.coeToPowerSeries.ringHom (R := K)).comp (Polynomial.mapRingHom (Int.castRingHom K))))

/-- A constant as such a series. -/
def cst (w : K) : Germ K := C (C (C w))

omit [CharZero K] in
theorem coef_apply (P : Polynomial ℤ) :
    coef K P = C (C ((P.map (Int.castRingHom K) : Polynomial K) : PowerSeries K)) := rfl

theorem constP_liftInt (P : Polynomial ℤ) : constP K (liftInt P) = coef K P := by
  have h : liftP K (liftInt P) = P.map (Int.castRingHom K) := by
    rw [liftP, liftInt, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [constP, h, coef_apply]

omit [CharZero K] in
theorem coef_ne_zero {P : Polynomial ℤ} (h : P.eval 0 = 1) : coef K P ≠ 0 := by
  intro e
  have h1 := congrArg (hassePair 0 0) e
  have h2 := congrArg (coeff 0) h1
  simp [coef_apply, hassePair, Polynomial.coeff_zero_eq_eval_zero, h] at h2

omit [CharZero K] in
theorem expand_coef (n : ℕ) (hn : n ≠ 0) (P : Polynomial ℤ) :
    expandParameters n hn (coef K P) = coef K (P.comp (Polynomial.X ^ n)) := by
  have h : (expandParameters n hn).comp (coef K) =
      (coef K).comp (Polynomial.compRingHom (Polynomial.X ^ n)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp [coef_apply, expandParameters, PowerSeries.expand_X]
  exact RingHom.congr_fun h P

omit [CharZero K] in
theorem expand_cst (n : ℕ) (hn : n ≠ 0) (w : K) : expandParameters n hn (cst w) = cst w := by
  simp [cst, expandParameters, PowerSeries.expand_C]

omit [CharZero K] in
theorem expand_eta (n : ℕ) (hn : n ≠ 0) : expandParameters n hn (X : Germ K) = X := by
  simp [expandParameters]

omit [CharZero K] in
theorem expand_u (n : ℕ) (hn : n ≠ 0) : expandParameters n hn (C X : Germ K) = C X := by
  simp [expandParameters]

omit [CharZero K] in
theorem expand_expand (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (f : Germ K) :
    expandParameters m hm (expandParameters n hn f) = expandParameters (m * n) (mul_ne_zero hm hn) f := by
  ext s r k
  have h (a : ℕ) (ha : a ≠ 0) (g : Germ K) : coeff k (coeff r (coeff s (expandParameters a ha g))) =
      coeff k (expand a ha (hassePair r s g)) := by
    rw [← hasse_expandParameters]
    rfl
  rw [h, h, hasse_expandParameters, PowerSeries.expand_mul]

variable {I : Type} {G : I → Type} (A D B : I → Polynomial ℤ) (g : ∀ i, G i → Polynomial ℤ)
  (h0 : ∀ i x, (g i x).eval 0 = 0)

/-- The equation (1.2) for polynomial inputs and no additional substitution, `q = 2`, `ℓ = 3`. -/
theorem solves_iff (i : I) (v w : K) (x : G i) (f : Germ K) :
    solves (polyData A D B g h0) i (v, w) x f ↔
      (∀ r s, coeff 0 (hassePair r s f) = 0) ∧
      f - (coef K (A i) + (cst w + X) * coef K (D i)) * expandParameters 2 two_ne_zero f -
        (cst v + C X) * coef K (B i) * expandParameters 6 (by decide) f = coef K (g i x) := by
  unfold solves
  refine and_congr_right fun _ => ?_
  have al : alphabet (polyData A D B g h0) i = {1, 3} := by
    ext d
    simp [alphabet, polyData]
  have wA : ∀ P : Polynomial ℤ, C (C ((liftP K (liftInt P)) : PowerSeries K)) = coef K P :=
    fun P => constP_liftInt P
  have b1 : branch (polyData A D B g h0) i (v, w) 1 =
      coef K (A i) + (cst w + X) * coef K (D i) := by
    have e : weight (polyData A D B g h0) i (v, w) 1 =
        liftP K (liftInt (A i)) + Polynomial.C w * liftP K (liftInt (D i)) := ite_eq_left rfl
    rw [branch, e, ite_eq_left rfl, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, map_add,
      map_add, map_mul, map_mul, wA, wA, show constP K ((polyData A D B g h0).D i) = coef K (D i) from
        constP_liftInt (D i)]
    simp only [cst]
    ring
  have b3 : branch (polyData A D B g h0) i (v, w) 3 = (cst v + C X) * coef K (B i) := by
    have e : weight (polyData A D B g h0) i (v, w) 3 = Polynomial.C v * liftP K (liftInt (B i)) := by
      simp [weight, polyData]
    have e2 : constP K ((polyData A D B g h0).B i) = coef K (B i) := constP_liftInt (B i)
    rw [branch, e, Polynomial.coe_mul, Polynomial.coe_C, map_mul, map_mul, wA, e2]
    simp only [cst, show ¬ (3 = 1) by decide, ite_false, ite_true]
    ring
  have s1 : II106.subst (2 * 1) f = expandParameters 2 two_ne_zero f := dite_eq_left two_ne_zero
  have s3 : II106.subst (2 * 3) f = expandParameters 6 (by decide) f := dite_eq_left (by decide)
  have den : constP K ((1 - Polynomial.X ^ ((polyData A D B g h0).a i x)) ^ ((polyData A D B g h0).b i x)) =
      coef K (1 - Polynomial.X) := by
    rw [← constP_liftInt]
    congr 1
    simp [polyData, liftInt]
  have num : constP K ((polyData A D B g h0).p i x) = coef K (g i x) * coef K (1 - Polynomial.X) := by
    rw [← map_mul]
    exact constP_liftInt _
  have nz : coef K (1 - Polynomial.X) ≠ 0 := coef_ne_zero (by simp)
  rw [al, Finset.sum_pair (by decide), b1, b3, s1, s3, den, num, mul_comm (coef K (g i x)),
    mul_right_inj' nz, sub_sub]

omit [CharZero K] in
/-- The value at zero of a product with a series in `z` that vanishes at zero, and similar closure facts. -/
theorem vanish_iff (f : Germ K) : (∀ r s, coeff 0 (hassePair r s f) = 0) ↔
    PowerSeries.map (PowerSeries.map (constantCoeff (R := K))) f = 0 := by
  constructor
  · intro h
    ext s r
    simpa [hassePair] using h r s
  · intro h r s
    have h1 := congrArg (fun z => coeff r (coeff s z)) h
    simpa [hassePair] using h1

end Germs

section Values
variable {K : Type} [Field K] [CharZero K] (Ω : Type) [NormedField Ω] [Algebra K Ω]

/-- The sum of `f` at `α^m`. -/
def sumAt (α : K) (m : ℕ) (f : PowerSeries K) : Ω :=
  ∑' k : ℕ, algebraMap K Ω (coeff k f) * (algebraMap K Ω α) ^ (m * k)

/-- Absolute convergence of that sum. -/
def Converges (α : K) (m : ℕ) (f : PowerSeries K) : Prop :=
  Summable fun k : ℕ => ‖algebraMap K Ω (coeff k f) * (algebraMap K Ω α) ^ (m * k)‖

variable {Ω}

omit [CharZero K] in
theorem Converges.add [CompleteSpace Ω] {α : K} {m : ℕ} {f g : PowerSeries K} (hf : Converges Ω α m f)
    (hg : Converges Ω α m g) :
    Converges Ω α m (f + g) ∧ sumAt Ω α m (f + g) = sumAt Ω α m f + sumAt Ω α m g := by
  have e (k : ℕ) : algebraMap K Ω (coeff k (f + g)) * (algebraMap K Ω α) ^ (m * k) =
      algebraMap K Ω (coeff k f) * (algebraMap K Ω α) ^ (m * k) +
        algebraMap K Ω (coeff k g) * (algebraMap K Ω α) ^ (m * k) := by
    rw [map_add, map_add, add_mul]
  constructor
  · unfold Converges
    simp only [e]
    exact (Summable.add hf hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
  · unfold sumAt
    simp only [e]
    exact hf.of_norm.tsum_add hg.of_norm

omit [CharZero K] in
theorem Converges.smul {α : K} {m : ℕ} {f : PowerSeries K} (hf : Converges Ω α m f) (c : K) :
    Converges Ω α m (C c * f) ∧ sumAt Ω α m (C c * f) = algebraMap K Ω c * sumAt Ω α m f := by
  have e (k : ℕ) : algebraMap K Ω (coeff k (C c * f)) * (algebraMap K Ω α) ^ (m * k) =
      algebraMap K Ω c * (algebraMap K Ω (coeff k f) * (algebraMap K Ω α) ^ (m * k)) := by
    rw [coeff_C_mul, map_mul, mul_assoc]
  constructor
  · unfold Converges
    simp only [e, norm_mul (algebraMap K Ω c)]
    exact hf.mul_left _
  · unfold sumAt
    simp only [e]
    exact tsum_mul_left

omit [CharZero K] in
theorem converges_zero (α : K) (m : ℕ) : Converges Ω α m 0 ∧ sumAt Ω α m (0 : PowerSeries K) = 0 := by
  constructor
  · simp [Converges, summable_zero]
  · simp [sumAt]

omit [CharZero K] in
theorem converges_sum [CompleteSpace Ω] {α : K} {m : ℕ} {J : Type} (s : Finset J) (f : J → PowerSeries K)
    (hf : ∀ i ∈ s, Converges Ω α m (f i)) :
    Converges Ω α m (∑ i ∈ s, f i) ∧ sumAt Ω α m (∑ i ∈ s, f i) = ∑ i ∈ s, sumAt Ω α m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using converges_zero α m
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨h3, h4⟩ := (hf a (Finset.mem_insert_self a s)).add h1
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨h3, by rw [h4, h2]⟩

omit [CharZero K] in
/-- Multiplication by `z`. -/
theorem converges_X_mul {α : K} {m : ℕ} {f : PowerSeries K} (hf : Converges Ω α m f) :
    Converges Ω α m (X * f) ∧ sumAt Ω α m (X * f) = algebraMap K Ω (α ^ m) * sumAt Ω α m f := by
  let u : ℕ → Ω := fun k => algebraMap K Ω (coeff k (X * f)) * (algebraMap K Ω α) ^ (m * k)
  have e (k : ℕ) : u (k + 1) =
      algebraMap K Ω (α ^ m) * (algebraMap K Ω (coeff k f) * (algebraMap K Ω α) ^ (m * k)) := by
    simp only [u, coeff_succ_X_mul, map_pow]
    ring
  have z : u 0 = 0 := by simp [u]
  constructor
  · refine (summable_nat_add_iff (f := fun k => ‖u k‖) 1).mp ?_
    simp only [e, norm_mul (algebraMap K Ω (α ^ m))]
    exact hf.mul_left _
  · have h : ∑' k, u (k + 1) = ∑' k, u k := by
      refine Function.Injective.tsum_eq (g := fun k => k + 1) (fun a b h => Nat.succ.inj h) (f := u) ?_
      intro k hk
      rcases k with _ | k
      · exact absurd z hk
      · exact ⟨k, rfl⟩
    change ∑' k, u k = _
    rw [← h]
    simp only [e]
    exact tsum_mul_left

omit [CharZero K] in
/-- Substitution of `z^n`. -/
theorem sumAt_expand (α : K) (m n : ℕ) (hn : n ≠ 0) (f : PowerSeries K) :
    sumAt Ω α m (expand n hn f) = sumAt Ω α (m * n) f := by
  let u : ℕ → Ω := fun k => algebraMap K Ω (coeff k (expand n hn f)) * (algebraMap K Ω α) ^ (m * k)
  have h : ∑' k, u (n * k) = ∑' k, u k := by
    refine Function.Injective.tsum_eq (g := fun k => n * k)
      (fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) h) (f := u) ?_
    intro k hk
    by_cases hd : n ∣ k
    · obtain ⟨c, rfl⟩ := hd
      exact ⟨c, rfl⟩
    · exact absurd (by simp [u, coeff_expand_of_not_dvd _ _ _ hd]) hk
  change ∑' k, u k = _
  rw [← h, sumAt]
  refine tsum_congr fun k => ?_
  simp only [u, coeff_expand_mul]
  rw [mul_assoc m n k]

omit [CharZero K] in
theorem theta_X (j : ℕ) : theta^[j] (X : PowerSeries K) = X := by
  ext n
  rw [coeff_theta_iterate, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

omit [CharZero K] in
theorem theta_add (j : ℕ) (f g : PowerSeries K) : theta^[j] (f + g) = theta^[j] f + theta^[j] g := by
  ext n
  simp [coeff_theta_iterate, mul_add]

omit [CharZero K] in
theorem theta_C_mul (j : ℕ) (c : K) (f : PowerSeries K) : theta^[j] (C c * f) = C c * theta^[j] f := by
  ext n
  simp only [coeff_theta_iterate, coeff_C_mul]
  ring

omit [CharZero K] in
theorem theta_zero (j : ℕ) : theta^[j] (0 : PowerSeries K) = 0 := by
  ext n
  simp

omit [CharZero K] in
theorem converges_X (α : K) (m : ℕ) : Converges Ω α m X ∧ sumAt Ω α m (X : PowerSeries K) =
    algebraMap K Ω (α ^ m) := by
  have h (k : ℕ) (hk : k ≠ 1) :
      algebraMap K Ω (coeff k (X : PowerSeries K)) * (algebraMap K Ω α) ^ (m * k) = 0 := by
    rw [coeff_X, ite_eq_right hk, map_zero, zero_mul]
  constructor
  · refine summable_of_ne_finset_zero (s := {1}) fun k hk => ?_
    rw [h k (by simpa using hk), norm_zero]
  · rw [sumAt, tsum_eq_single 1 h]
    simp

variable (Ω)

/-- The Main Theorem for the four inputs `z, z², z⁴, z⁶`, for the values in `Ω`: at every `α ∈ K` with
`0 < |α| < 1`, for all permitted nodes, all values at odd labels are independent. -/
def BaseIndependence (K : Type) [Field K] [CharZero K] [Algebra K Ω] : Prop :=
  ∀ (j : K →+* PadicAlgCl 3) (N : Unit → Set (K × K)),
    (∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
    ∀ F : Block N → Fin 4 → Germ K, (∀ b g, solves base b.1 b.2.val g (F b g)) →
    ∀ α : K, 0 < ‖algebraMap K Ω α‖ → ‖algebraMap K Ω α‖ < 1 →
      AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Fin 4) N Ω α F 0)

omit [CharZero K] in
theorem parameter_ne_zero {j : K →+* PadicAlgCl 3} {v : K} (h : ‖j v‖ = 1) : v ≠ 0 := by
  rintro rfl
  rw [map_zero, norm_zero] at h
  exact zero_ne_one h

/-- The long weight of `base` is the constant `v`, so (1.3) holds at every point. -/
theorem base_pivot {j : K →+* PadicAlgCl 3} {N : Unit → Set (K × K)}
    (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (α : K) (H : ℕ) (b : Block N) :
    pivot base N α H b := by
  have hv := parameter_ne_zero (hN b.1 b.2.val b.2.property).1
  have e : weight base b.1 b.2.val 3 = Polynomial.C b.2.val.1 := by
    simp [weight, base, polyData, liftInt, liftP]
  intro i
  refine ⟨3, ⟨by simp [alphabet], ?_, fun n => Real.log n, ?_, ?_⟩, ?_⟩
  · rw [e]
    exact Polynomial.C_ne_zero.mpr hv
  · intro a b ha hb
    dsimp only
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  · intro d hd _ ne
    simp only [alphabet, base, polyData, Finset.mem_insert, Finset.notMem_empty, or_false, ne] at hd
    subst hd
    exact Real.log_lt_log (by simp) (by norm_num)
  · intro n _ _
    rw [e, Polynomial.eval_C]
    exact hv

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]

/-- The Main Theorem for the four inputs, at an infinite place. Uses: OpenAI library (through Theorem A.1). -/
theorem base_complex [Algebra K ℂ] : BaseIndependence ℂ K := by
  intro j N hN F sol α h0 h1
  exact (II204.main204 base N j α (by decide) (by decide) (base_tests (AlgebraicClosure (ZMod 3))) h0 h1 hN F
    sol).1 (base_pivot hN α 0)

omit Ω [NormedField Ω] [Algebra K Ω] in
/-- The Main Theorem for the four inputs, at a finite place. Uses: OpenAI library (through Theorem A.1). -/
theorem base_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω] : BaseIndependence Ω K := by
  intro j N hN F sol α h0 h1
  exact (II204.finite204 (p := p) base N j α (by decide) (by decide) (base_tests (AlgebraicClosure (ZMod 3)))
    h0 h1 hN F sol).1 (base_pivot hN α 0)

end Values

end CandidateII.Joint.Failing
