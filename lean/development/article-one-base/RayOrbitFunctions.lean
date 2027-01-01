import RayVanishing
import PublishedSubspaceInterface
import Mathlib.Order.Filter.Germ.Basic

/-! Regularity of rational functions on scalar common-point orbits,
as used in §8 of Adamczewski--Faverjon. The evaluation is the actual
sequence of values modulo eventual equality. -/
namespace ArticleI.Manuscript
open Filter Finset
open scoped BigOperators

theorem scalarRayGermHasNonzeroSum (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b r : ℝ) (bp : 0 < b) (bl : b < 1) (rp : 0 < r)
    (c : (I → ℕ) → ℂ) (cn : c ≠ 0)
    (converges : Summable (fun a => ‖c a‖ * r^(∑ i, a i))) :
    ∀ᶠ t : ℕ in atTop, ∃ v : ℂ, v ≠ 0 ∧
      HasSum (fun a => c a * ∏ i, (((b : ℂ) ^ (q i ^ k i t)) ^ a i)) v := by
  obtain ⟨depths, C, u, hC, hu, compare⟩ := rayCommonScaleOfBoundedDepthError q hq k E error
  have product (t : ℕ) (a : I → ℕ) :
      ∏ i, (((b : ℂ) ^ (q i ^ k i t)) ^ a i) =
        (b : ℂ)^rayMonomialWeight (fun i => q i ^ k i t) a := by
    simp_rw [← pow_mul]
    exact Finset.prod_pow_eq_pow_sum univ _ _
  filter_upwards [rayNonvanishingOfComparablePowers subspace q hq independent k depths
    C hC u hu compare b r bp bl rp c cn converges] with t ht
  simpa only [product] using ht

theorem reciprocalRayGermHasNonzeroSumOfPublished
    (external : PublishedEffectiveSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℕ) (hb : 2 ≤ b) (r : ℝ) (rp : 0 < r)
    (c : (I → ℕ) → ℂ) (cn : c ≠ 0)
    (converges : Summable (fun a => ‖c a‖ * r^(∑ i, a i))) :
    ∀ᶠ t : ℕ in atTop, ∃ v : ℂ, v ≠ 0 ∧
      HasSum (fun a => c a * ∏ i, ((((b : ℂ)⁻¹) ^ (q i ^ k i t)) ^ a i)) v := by
  have qsub := rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace external)))
  have large : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
    scalarRayGermHasNonzeroSum qsub q hq independent k E error (b : ℝ)⁻¹ r
      (inv_pos.mpr (zero_lt_one.trans large)) (inv_lt_one_of_one_lt₀ large) rp c cn converges

theorem rayPolynomialEventuallyNonzero (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℝ) (bp : 0 < b) (bl : b < 1) (P : MvPolynomial I ℂ) (pn : P ≠ 0) :
    ∀ᶠ t : ℕ in atTop, MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) P ≠ 0 := by
  classical
  let e : (I →₀ ℕ) ≃ (I → ℕ) := Finsupp.equivFunOnFinite
  let c (a : I → ℕ) := P.coeff (e.symm a)
  have nonzero : c ≠ 0 := by
    intro eq
    apply pn
    ext a
    have read := congrFun eq (e a)
    simpa [c] using read
  let support := P.support.map e.toEmbedding
  have zero (a : I → ℕ) (ha : a ∉ support) : c a = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hs
    exact ha (mem_map.mpr ⟨_, hs, e.apply_symm_apply a⟩)
  have converges : Summable (fun a => ‖c a‖ * (1 : ℝ)^(∑ i, a i)) :=
    summable_of_ne_finset_zero (s := support) fun a ha => by simp [zero a ha]
  filter_upwards [scalarRayGermHasNonzeroSum subspace q hq independent k E error b 1 bp bl
    one_pos c nonzero converges] with t ht
  obtain ⟨v, vn, value⟩ := ht
  have read : MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) P =
      ∑ a ∈ support, c a * ∏ i, ((b : ℂ) ^ (q i ^ k i t)) ^ a i := by
    rw [MvPolynomial.eval_eq', Finset.sum_map]
    simp [c, e]
  have hs : HasSum (fun a => c a * ∏ i, ((b : ℂ) ^ (q i ^ k i t)) ^ a i)
      (MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) P) := by
    rw [read]
    exact hasSum_sum_of_ne_finset_zero (fun a ha => by simp [zero a ha])
  exact (hs.unique value).trans_ne vn

/-- Each polynomial is evaluated along the same ray trajectory. -/
noncomputable def rayPolynomialGerm {I : Type} (q : I → ℕ) (k : I → ℕ → ℕ) (b : ℝ) :
    MvPolynomial I ℂ →+* Germ (atTop : Filter ℕ) ℂ :=
  (Germ.coeRingHom atTop).comp {
    toFun := fun P t => MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) P
    map_zero' := by ext t; simp
    map_one' := by ext t; simp
    map_add' := by intro P Q; ext t; exact map_add (MvPolynomial.eval _) P Q
    map_mul' := by intro P Q; ext t; exact map_mul (MvPolynomial.eval _) P Q }

/-- Evaluation on the orbit extends to the full rational function field.
A nonzero polynomial is inverted using the eventual nonvanishing proof. -/
noncomputable def rayRationalGerm (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℝ) (bp : 0 < b) (bl : b < 1) :
    FractionRing (MvPolynomial I ℂ) →+* Germ (atTop : Filter ℕ) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I ℂ)) (g := rayPolynomialGerm q k b)
    (by
      intro P
      let f (t : ℕ) := MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) P.val
      have pn : P.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp P.property
      change IsUnit (↑f : Germ (atTop : Filter ℕ) ℂ)
      apply IsUnit.of_mul_eq_one
        (((fun t => (f t)⁻¹) : ℕ → ℂ) : Germ (atTop : Filter ℕ) ℂ)
      rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
      filter_upwards [rayPolynomialEventuallyNonzero subspace q hq independent k E error b bp bl P pn]
        with t nt
      exact mul_inv_cancel₀ nt)

/-- The extension is an embedding, since a ring homomorphism from a
field into the nontrivial ring of eventual sequence values is injective. -/
theorem rayRationalGerm_injective (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℝ) (bp : 0 < b) (bl : b < 1) :
    Function.Injective (rayRationalGerm subspace q hq independent k E error b bp bl) :=
  (rayRationalGerm subspace q hq independent k E error b bp bl).injective

/-- The germ of a fraction is exactly the sequence of ordinary
quotients at every sufficiently large orbit index. -/
theorem rayRationalGerm_mk' (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℝ) (bp : 0 < b) (bl : b < 1) (P : MvPolynomial I ℂ)
    (Q : nonZeroDivisors (MvPolynomial I ℂ)) :
    rayRationalGerm subspace q hq independent k E error b bp bl
        (IsLocalization.mk' (FractionRing (MvPolynomial I ℂ)) P Q) =
      (((fun t => MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) P /
        MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) Q.val) : ℕ → ℂ) :
          Germ (atTop : Filter ℕ) ℂ) := by
  unfold rayRationalGerm
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  let ev (F : MvPolynomial I ℂ) (t : ℕ) :=
    MvPolynomial.eval (fun i => (b : ℂ) ^ (q i ^ k i t)) F
  change Germ.ofFun (l := (atTop : Filter ℕ)) (ev P) =
    Germ.ofFun (l := (atTop : Filter ℕ)) (ev Q.val) *
      Germ.ofFun (l := (atTop : Filter ℕ)) (fun t => ev P t / ev Q.val t)
  rw [← Germ.coe_mul, Germ.coe_eq]
  have Qn : Q.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q.property
  filter_upwards [rayPolynomialEventuallyNonzero subspace q hq independent k E error b bp bl Q Qn]
    with t regular
  change ev P t = ev Q.val t * (ev P t / ev Q.val t)
  rw [mul_comm, div_mul_cancel₀ _ regular]

end ArticleI.Manuscript
