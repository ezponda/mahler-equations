import BandGroups

/-! Degree-zero multiplication preserves the entire quotient grading. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

variable {S G : Type} [AddMonoid G]

/-- Retain all coefficients in the chosen set of grades. A set of grades
can be infinite, since a polynomial has finite support. -/
noncomputable def selectBandGrades (grade : (S →₀ ℕ) →+ G) (allowed : G → Prop)
    (P : MvPolynomial S K) : MvPolynomial S K :=
  ∑ a ∈ P.support, monomial a (if allowed (grade a) then P.coeff a else 0)

theorem coeffSelectBandGrades (grade : (S →₀ ℕ) →+ G) (allowed : G → Prop)
    (P : MvPolynomial S K) (a : S →₀ ℕ) :
    (selectBandGrades grade allowed P).coeff a =
      if allowed (grade a) then P.coeff a else 0 := by
  by_cases h : a ∈ P.support
  · simp [selectBandGrades,coeff_sum,coeff_monomial,h]
  · have z := notMem_support_iff.mp h
    simp [selectBandGrades,coeff_sum,coeff_monomial,h,z]

theorem selectBandGradesMul (grade : (S →₀ ℕ) →+ G) (allowed : G → Prop)
    (D U : MvPolynomial S K)
    (zeroGrade : ∀ a ∈ D.support, grade a = 0) :
    selectBandGrades grade allowed (D*U) = D*selectBandGrades grade allowed U := by
  apply MvPolynomial.ext
  intro a
  rw [coeffSelectBandGrades,coeff_mul,coeff_mul]
  simp_rw [coeffSelectBandGrades]
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro p hp
  by_cases h : D.coeff p.1 = 0
  · simp [h]
  · have repr : p.1+p.2 = a := mem_antidiagonal.mp hp
    have same : grade a = grade p.2 := by
      rw [← repr,map_add,zeroGrade _ (mem_support_iff.mpr h),zero_add]
    rw [same]
    by_cases allow : allowed (grade p.2) <;> simp [allow]

/-- In a graded polynomial identity, an isolated block is divisible by
the whole degree-zero factor. Consequently repeated factors are kept. -/
theorem isolatedBandGradesDvd (grade : (S →₀ ℕ) →+ G) (allowed : G → Prop)
    (A D U Q other : MvPolynomial S K) (identity : A = D*U+Q+other)
    (zeroGrade : ∀ a ∈ D.support, grade a = 0)
    (outsideA : ∀ a ∈ A.support, ¬ allowed (grade a))
    (outsideOther : ∀ a ∈ other.support, ¬ allowed (grade a))
    (insideQ : ∀ a ∈ Q.support, allowed (grade a)) : D ∣ Q := by
  have outside (P : MvPolynomial S K) (h : ∀ a ∈ P.support, ¬ allowed (grade a)) :
      selectBandGrades grade allowed P = 0 := by
    apply MvPolynomial.ext
    intro a
    rw [coeffSelectBandGrades]
    by_cases ha : a ∈ P.support
    · simp [h a ha]
    · simp [notMem_support_iff.mp ha]
  have inside : selectBandGrades grade allowed Q = Q := by
    apply MvPolynomial.ext
    intro a
    rw [coeffSelectBandGrades]
    by_cases ha : a ∈ Q.support
    · simp [insideQ a ha]
    · simp [notMem_support_iff.mp ha]
  have plus (P R : MvPolynomial S K) :
      selectBandGrades grade allowed (P+R) =
        selectBandGrades grade allowed P + selectBandGrades grade allowed R := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_add,coeffSelectBandGrades]
    by_cases h : allowed (grade a) <;> simp [h]
  have image := congrArg (selectBandGrades grade allowed) identity
  rw [outside A outsideA,plus,plus,outside other outsideOther,inside,
    selectBandGradesMul grade allowed D U zeroGrade,add_zero] at image
  refine ⟨-selectBandGrades grade allowed U, ?_⟩
  calc
    Q = -(D * selectBandGrades grade allowed U) :=
      eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm Q] using image.symm)
    _ = D * -selectBandGrades grade allowed U :=
      (mul_neg D (selectBandGrades grade allowed U)).symm

/-- Pairwise minors give a grading which is constant on every line
parallel to a ray. This works also for nonprimitive representatives. -/
def rayBandGrade (u : S →₀ ℕ) : (S →₀ ℕ) →+ (S → S → ℤ) where
  toFun a p q := (a p : ℤ)*u q - (a q : ℤ)*u p
  map_zero' := by ext p q; simp
  map_add' a b := by
    ext p q
    simp only [Finsupp.add_apply,Nat.cast_add,Pi.add_apply]
    ring

theorem rayBandGradeSelf (u : S →₀ ℕ) : rayBandGrade u u = 0 := by
  ext p q
  change (u p : ℤ)*u q - (u q : ℤ)*u p = 0
  ring

/-- All powers and coefficients of a full ray factor have grade zero. -/
theorem rayFactorZeroGrade (grade : (S →₀ ℕ) →+ G)
    (u : S →₀ ℕ) (zero : grade u = 0) (d : Polynomial K) :
    ∀ a ∈ (Polynomial.aeval (monomial u (1:K)) d : MvPolynomial S K).support,
      grade a = 0 := by
  induction d using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a ha
    rw [map_add,mem_support_iff,MvPolynomial.coeff_add] at ha
    by_cases h : (Polynomial.aeval (monomial u (1:K)) p : MvPolynomial S K).coeff a = 0
    · exact hq _ (mem_support_iff.mpr (by simpa [h] using ha))
    · exact hp _ (mem_support_iff.mpr h)
  | monomial n c =>
    intro a ha
    rw [Polynomial.aeval_monomial,algebraMap_eq,monomial_pow,C_mul_monomial] at ha
    rw [mem_support_iff,coeff_monomial] at ha
    have same : n • u = a := by
      by_contra no
      exact ha (if_neg no)
    rw [← same,map_nsmul,zero,nsmul_zero]

/-- Two points in the same ray grade have their coordinate displacement
determined by their displacement in the logarithmic band. -/
theorem rayGradeDisplacement [Fintype S] (u a b : S →₀ ℕ) (w : S → ℝ)
    (same : rayBandGrade u a = rayBandGrade u b) (p : S) :
    ((a p : ℝ)-b p) * (∑ q : S, w q * u q) =
      (u p : ℝ) * (∑ q : S, w q * ((a q : ℝ)-b q)) := by
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  have h := congrFun (congrFun same p) q
  change (a p : ℤ)*u q-(a q : ℤ)*u p = (b p : ℤ)*u q-(b q : ℤ)*u p at h
  have hr : (a p : ℝ)*u q-(a q : ℝ)*u p =
      (b p : ℝ)*u q-(b q : ℝ)*u p := by exact_mod_cast h
  linear_combination w q * hr

/-- The whole factor's grading separates region pairs whose coordinate
distance exceeds the constant permitted by their common band width. -/
theorem rayGradeSeparated [Fintype S] (u a b : S →₀ ℕ) (w : S → ℝ)
    (hwidth : 0 < ∑ q : S, w q * u q) (E : ℝ)
    (band : |∑ q : S, w q * ((a q : ℝ)-b q)| ≤ E) (p : S)
    (gap : E * u p / (∑ q : S, w q * u q) < |(a p : ℝ)-b p|) :
    rayBandGrade u a ≠ rayBandGrade u b := by
  intro same
  have e := congrArg abs (rayGradeDisplacement u a b w same p)
  simp only [abs_mul,abs_of_pos hwidth, abs_of_nonneg (show (0 : ℝ) ≤ u p from Nat.cast_nonneg _)] at e
  have bound : |(a p : ℝ)-b p| ≤ E * u p / (∑ q : S, w q * u q) := by
    apply (le_div_iff₀ hwidth).mpr
    rw [e,mul_comm E]
    exact mul_le_mul_of_nonneg_left band (Nat.cast_nonneg (u p))
  exact gap.not_ge bound

/-- The binomial case uses the full ray factor in the divisibility
conclusion. A grade witness comes from one supported exponent of Q. -/
theorem wholeRayFactorDvd [Fintype S] (u : S →₀ ℕ) (d : Polynomial K)
    (w : S → ℝ) (hwidth : 0 < ∑ q : S, w q * u q) (E : ℝ)
    (A U Q other : MvPolynomial S K)
    (identity : A = (Polynomial.aeval (monomial u (1:K)) d)*U+Q+other)
    (numerator : ∀ a ∈ Q.support, ∀ b ∈ A.support, rayBandGrade u a ≠ rayBandGrade u b)
    (separate : ∀ a ∈ Q.support, ∀ b ∈ other.support,
      |∑ q : S, w q * ((a q : ℝ)-b q)| ≤ E ∧
      ∃ p : S, E * u p / (∑ q : S, w q * u q) < |(a p : ℝ)-b p|) :
    (Polynomial.aeval (monomial u (1:K)) d : MvPolynomial S K) ∣ Q := by
  apply isolatedBandGradesDvd (rayBandGrade u)
    (fun g => ∃ a ∈ Q.support, rayBandGrade u a = g) A _ U Q other identity
    (rayFactorZeroGrade (rayBandGrade u) u (rayBandGradeSelf u) d)
  · rintro b hb ⟨a,ha,same⟩
    exact numerator a ha b hb same
  · rintro b hb ⟨a,ha,same⟩
    obtain ⟨band,p,hp⟩ := separate a ha b hb
    exact rayGradeSeparated u a b w hwidth E band p hp same
  · exact fun a ha => ⟨a,ha,rfl⟩

open Filter in
open scoped Topology in
/-- If two sequences remain in the same ray grade, their scaled limits
can differ only parallel to that ray. This applies both to two band
directions and to a band direction and the bounded numerator. -/
theorem rayGradeLimit [Fintype S] (u : S →₀ ℕ) (a b : ℕ → S →₀ ℕ)
    (T : ℕ → ℝ) (v z w : S → ℝ)
    (ha : ∀ p, Tendsto (fun n => (a n p : ℝ)/T n) atTop (𝓝 (v p)))
    (hb : ∀ p, Tendsto (fun n => (b n p : ℝ)/T n) atTop (𝓝 (z p)))
    (same : ∀ᶠ n in atTop, rayBandGrade u (a n) = rayBandGrade u (b n)) (p : S) :
    (v p-z p) * (∑ q : S, w q * u q) =
      (u p : ℝ) * ((∑ q : S, w q*v q) - ∑ q : S, w q*z q) := by
  have minors (q : S) : v p * (u q : ℝ) - v q * (u p : ℝ) =
      z p * (u q : ℝ) - z q * (u p : ℝ) := by
    have la := ((ha p).mul_const (u q : ℝ)).sub ((ha q).mul_const (u p : ℝ))
    have lb := ((hb p).mul_const (u q : ℝ)).sub ((hb q).mul_const (u p : ℝ))
    apply tendsto_nhds_unique_of_eventuallyEq la lb
    filter_upwards [same] with n eq
    have h := congrFun (congrFun eq p) q
    change (a n p : ℤ)*u q-(a n q : ℤ)*u p = (b n p : ℤ)*u q-(b n q : ℤ)*u p at h
    have hr : (a n p : ℝ)*u q-(a n q : ℝ)*u p =
        (b n p : ℝ)*u q-(b n q : ℝ)*u p := by exact_mod_cast h
    calc
      (a n p : ℝ)/T n*(u q : ℝ) - (a n q : ℝ)/T n*(u p : ℝ) =
        ((a n p : ℝ)*u q-(a n q : ℝ)*u p)/T n := by ring
      _ = ((b n p : ℝ)*u q-(b n q : ℝ)*u p)/T n := by rw [hr]
      _ = _ := by ring
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  linear_combination w q * minors q

end ArticleI.Manuscript
