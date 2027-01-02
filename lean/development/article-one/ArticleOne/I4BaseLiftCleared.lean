import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMain

noncomputable section
namespace I4Base.Disc
open MvPolynomial Finset
open scoped Polynomial Classical
variable {K I R : Type} [Field K] [CommRing R]

/-- Evaluate the degree-homogenized monomials at (D X_i+T_i,D). -/
def clearedCore (D : K[X]) (T : I → K[X]) (P : MvPolynomial I K) : MvPolynomial I K[X] :=
  ∑ a ∈ P.support,
    C (Polynomial.C (P.coeff a) * D ^ (P.totalDegree - a.degree)) *
      a.prod fun i n => (C D * X i + C (T i)) ^ n

theorem evalClearedCore (f : K →+* R) (g : K[X] →+* R)
    (compatible : ∀ a, g (Polynomial.C a) = f a)
    (D : K[X]) (T : I → K[X]) (P : MvPolynomial I K) (x v : I → R)
    (h : ∀ i, g D * x i + g (T i) = g D * v i) :
    eval₂Hom g x (clearedCore D T P) = (g D) ^ P.totalDegree * eval₂Hom f v P := by
  classical
  have sumEval : eval₂Hom f v P = ∑ a ∈ P.support, eval₂Hom f v (monomial a (P.coeff a)) := by
    rw [← map_sum, ← as_sum P]
  rw [sumEval, mul_sum, clearedCore, map_sum]
  apply sum_congr rfl
  intro a ha
  have split : (∏ i ∈ a.support, (g D * v i)^a i) =
      (g D)^a.degree * ∏ i ∈ a.support, v i^a i := by
    rw [show a.degree = ∑ i ∈ a.support, a i from rfl]
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [map_mul, eval₂Hom_C, compatible, map_pow, Finsupp.prod, map_prod,
    map_add, eval₂Hom_X', h, eval₂Hom_monomial]
  rw [split]
  have deg : a.degree ≤ P.totalDegree := le_totalDegree ha
  calc
    _ = (g D ^ (P.totalDegree - a.degree) * g D ^ a.degree) *
        (f (P.coeff a) * ∏ i ∈ a.support, v i^a i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel deg]

variable (e : K →+* ℂ)

/-- Clear a finite list using one denominator in the same disc submonoid. -/
theorem commonDenominator [Fintype I] (r : I → Regular e) :
    ∃ (D : denominators e) (n : I → K[X]),
      ∀ i, algebraMap K[X] (Regular e) (D : K[X]) * r i = algebraMap K[X] (Regular e) (n i) := by
  choose p hp using fun i => IsLocalization.surj (denominators e) (r i)
  let d (i : I) := (p i).2
  let D := ∏ i, d i
  have dvd (i : I) : (d i : K[X]) ∣ (D : K[X]) := by
    rw [Submonoid.coe_finsetProd]
    exact dvd_prod_of_mem (fun j => (d j : K[X])) (mem_univ i)
  choose q hq using dvd
  refine ⟨D,fun i => (p i).1 * q i,?_⟩
  intro i
  have hi := hp i
  change r i * algebraMap K[X] (Regular e) (d i : K[X]) = _ at hi
  rw [hq i, map_mul, map_mul, mul_comm _ (r i), ← mul_assoc, hi]

private theorem evalX_eq_map {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) :
    eval₂Hom (C.comp f) (X : I → MvPolynomial I B) = MvPolynomial.map f := by
  ext i <;> simp

/-- Polynomial lift with normalization at the specialization point. -/
def clearedLift (r : I → Regular e) (D : K[X]) (n : I → K[X])
    (α : K) (hα : ‖e α‖ < 1) (P : MvPolynomial I K) : MvPolynomial I K[X] :=
  C (Polynomial.C ((D.eval α)⁻¹)) ^ P.totalDegree *
    clearedCore D (fun i => D * Polynomial.C (point e α hα (r i)) - n i) P

theorem clearLift (r : I → Regular e) (D : denominators e) (n : I → K[X])
    (clear : ∀ i, algebraMap K[X] (Regular e) (D : K[X]) * r i = algebraMap K[X] (Regular e) (n i))
    (α : K) (hα : ‖e α‖ < 1) (P : MvPolynomial I K) (nz : P ≠ 0) :
    let Q := clearedLift e r (D : K[X]) n α hα P
    let shift : I → Regular e := fun i => algebraMap K (Regular e) (point e α hα (r i)) - r i
    let original : MvPolynomial I (Regular e) := aeval (fun i => X i + C (shift i)) P
    let scale : Regular e := algebraMap K[X] (Regular e) (D : K[X]) *
      algebraMap K (Regular e) (((D : K[X]).eval α)⁻¹)
    MvPolynomial.map (algebraMap K[X] (Regular e)) Q = C (scale ^ P.totalDegree) * original ∧
    MvPolynomial.map (Polynomial.evalRingHom α) Q = P ∧ Q.totalDegree = P.totalDegree := by
  intro Q shift original scale
  let ι := algebraMap K[X] (Regular e)
  let π := point e α hα
  let d := (D : K[X]).eval α
  have dn : d ≠ 0 := by
    intro z
    apply D.property (e α) hα
    rw [Polynomial.eval₂_at_apply, show (D : K[X]).eval α = 0 from z, map_zero]
  let T i := (D : K[X]) * Polynomial.C (π (r i)) - n i
  have const (a : K) : ι (Polynomial.C a) = algebraMap K (Regular e) a := by
    change ι (algebraMap K K[X] a) = _
    exact IsScalarTower.algebraMap_apply K K[X] (Regular e) a |>.symm
  have coeff (i : I) : ι (T i) = ι (D : K[X]) * shift i := by
    simp only [T, map_sub, map_mul, const, shift, mul_sub]
    rw [← clear i]
  have linear (i : I) : C (ι (D : K[X])) * X i + C (ι (T i)) =
      C (ι (D : K[X])) * (X i + C (shift i)) := by
    rw [coeff, map_mul, mul_add]
  have scaled := evalClearedCore ((C : Regular e →+* MvPolynomial I (Regular e)).comp
      (algebraMap K (Regular e))) (C.comp ι) (fun a => congrArg C (const a))
    (D : K[X]) T P X (fun i => X i + C (shift i)) linear
  rw [evalX_eq_map] at scaled
  change MvPolynomial.map ι (clearedCore (D : K[X]) T P) = C (ι (D : K[X]))^P.totalDegree * original at scaled
  have image : MvPolynomial.map ι Q = C (scale ^ P.totalDegree) * original := by
    change MvPolynomial.map ι (C (Polynomial.C (d⁻¹)) ^ P.totalDegree *
      clearedCore (D : K[X]) T P) = _
    rw [map_mul, map_pow, map_C, const, scaled, ← mul_assoc, ← mul_pow, ← map_mul,
      show algebraMap K (Regular e) d⁻¹ * ι (D : K[X]) = scale from mul_comm .., ← map_pow]
  have specialize : MvPolynomial.map π.toRingHom original = P :=
    Lift.specialize shift π (fun i => by simp [shift,π]) P
  have evalScale : π scale = 1 := by
    change π (ι (D : K[X]) * algebraMap K (Regular e) d⁻¹) = 1
    rw [map_mul, π.commutes]
    change point e α hα (algebraMap K[X] (Regular e) (D : K[X])) * d⁻¹ = 1
    exact (congrArg (· * d⁻¹) (point_poly e α hα (D : K[X]))).trans (mul_inv_cancel₀ dn)
  have composition : π.toRingHom.comp ι = Polynomial.evalRingHom α :=
    RingHom.ext (fun p => point_poly e α hα p)
  have spec := congrArg (MvPolynomial.map π.toRingHom) image
  rw [MvPolynomial.map_map, composition, map_mul, map_C] at spec
  change MvPolynomial.map (Polynomial.evalRingHom α) Q =
    C (π (scale ^ P.totalDegree)) * MvPolynomial.map π.toRingHom original at spec
  rw [map_pow, evalScale, one_pow, map_one, one_mul, specialize] at spec
  have inj := IsLocalization.injective (S := Regular e) (denom_le e)
  have sameDegree : (MvPolynomial.map ι Q).totalDegree = Q.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective Q inj]
  have ns : C (scale ^ P.totalDegree) ≠ (0 : MvPolynomial I (Regular e)) := by
    have ns' : scale ≠ 0 := fun h => by rw [h, map_zero] at evalScale; exact zero_ne_one evalScale
    exact fun h => (pow_ne_zero _ ns') (C_injective I (Regular e) (h.trans C_0.symm))
  have no : original ≠ 0 := fun h => nz (specialize.symm.trans (h ▸ map_zero _))
  have origDegree := (Lift.lifted (Function.LeftInverse.injective (g := π) π.commutes)
    shift P).1
  refine ⟨image,spec,?_⟩
  rw [← sameDegree, image, totalDegree_mul_of_isDomain ns no, totalDegree_C, zero_add]
  exact origDegree

end I4Base.Disc

namespace I4Base
open ArticleI MvPolynomial
open scoped Polynomial

/-- The denominator of the polynomial lift is chosen once for the list,
before the relation and the specialization point. -/
theorem uniformClearedLiftingAtOpeningOrMark [ExternalInput.Evertse] {I : Type} [Fintype I] (opening : OpeningTheorem)
    (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (r : I → Disc.Regular embed) (D : Disc.denominators embed) (n : I → K[X]),
      (∀ i, algebraMap K[X] (Disc.Regular embed) (D : K[X]) * r i =
        algebraMap K[X] (Disc.Regular embed) (n i)) ∧
      ∀ a (ha : InDisc a), (OpeningCases f a ∨ ∃ e, printedMark a e) →
      ∀ (P : MvPolynomial I K), P ≠ 0 →
        eval₂Hom embed (fun i => Disc.value embed (f i) (embed a)) P = 0 →
        let Q := Disc.clearedLift embed r (D : K[X]) n a ha.2 P
        MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
          Q.totalDegree = P.totalDegree ∧
          eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom f Q = 0 := by
  obtain ⟨J,inst,B,lifts⟩ := uniformLiftingAtOpeningOrMark opening f hf
  let _ : Fintype J := inst
  obtain ⟨D,n,clear⟩ := Disc.commonDenominator embed B.r
  refine ⟨B.r,D,n,clear,?_⟩
  intro a ha allowed P nz rel Q
  obtain ⟨_,_,_,zero⟩ := lifts a ha allowed P nz rel
  obtain ⟨image,spec,degree⟩ := Disc.clearLift embed B.r D n clear a ha.2 P nz
  refine ⟨spec,degree,?_⟩
  have ψ : (Disc.series embed).toRingHom.comp (algebraMap K[X] (Disc.Regular embed)) =
      (Polynomial.coeToPowerSeries.algHom K).toRingHom :=
    RingHom.ext fun p => by
      change Disc.series embed (algebraMap K[X] (Disc.Regular embed) p) =
        Polynomial.coeToPowerSeries.algHom K p
      rw [Disc.series_poly, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
        PowerSeries.map_id, id_eq]
  have vanish := congrArg (eval₂Hom (Disc.series embed).toRingHom f) image
  rw [eval₂Hom_map_hom, ψ, map_mul, zero, mul_zero] at vanish
  exact vanish

end I4Base
