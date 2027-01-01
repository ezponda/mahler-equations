import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import ArticleOne.I4BaseLift
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace I4Base.Disc
open Polynomial
variable {K : Type} [Field K] (e : K →+* ℂ)

/-- Denominators with no complex zero in the open unit disc. -/
def denominators : Submonoid K[X] where
  carrier := {d | ∀ w : ℂ, ‖w‖ < 1 → d.eval₂ e w ≠ 0}
  one_mem' := by simp
  mul_mem' {p q} hp hq := fun w hw => by
    rw [eval₂_mul]
    exact mul_ne_zero (hp w hw) (hq w hw)

abbrev Regular := Localization (denominators e)

theorem atZero (d : denominators e) : (d : K[X]).coeff 0 ≠ 0 := by
  intro h
  have hn := d.property 0 (by simp)
  exact hn (by rw [← map_zero e, eval₂_at_apply, ← coeff_zero_eq_eval_zero, h])

theorem denom_le : denominators e ≤ nonZeroDivisors K[X] := by
  intro d h
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro z
  exact atZero e ⟨d,h⟩ (by simp [z])

instance : IsDomain (Regular e) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (S := Regular e) (denom_le e)

/-- One element of the localization represents the fraction at all points. -/
def fraction (n : K[X]) (d : denominators e) : Regular e :=
  IsLocalization.mk' _ n d

def point (α : K) (hα : ‖e α‖ < 1) : Regular e →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := denominators e) (f := Polynomial.aeval α) fun d =>
    isUnit_iff_ne_zero.mpr (fun z => d.property (e α) hα (by
      rw [eval₂_at_apply]
      exact (congrArg e (by simpa using z : (d : K[X]).eval α = 0)).trans (map_zero e)))

def series : Regular e →ₐ[K] PowerSeries K :=
  IsLocalization.liftAlgHom (M := denominators e) (f := Polynomial.coeToPowerSeries.algHom K) fun d =>
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
        Polynomial.constantCoeff_coe]
      exact isUnit_iff_ne_zero.mpr (atZero e d))

@[simp] theorem point_poly (α : K) (hα : ‖e α‖ < 1) (p : K[X]) :
    point e α hα (algebraMap K[X] (Regular e) p) = p.eval α := by
  rw [point,IsLocalization.coe_liftAlgHom,IsLocalization.lift_eq]
  exact Polynomial.aeval_def α p

@[simp] theorem series_poly (p : K[X]) :
    series e (algebraMap K[X] (Regular e) p) = (p : PowerSeries K) := by
  rw [series,IsLocalization.coe_liftAlgHom,IsLocalization.lift_eq]
  change Polynomial.coeToPowerSeries.algHom K p = _
  simp

theorem point_fraction (n : K[X]) (d : denominators e) (α : K) (hα : ‖e α‖ < 1) :
    point e α hα (fraction e n d) = n.eval α / (d : K[X]).eval α := by
  have hn : (d : K[X]).eval α ≠ 0 := by
    intro z
    apply d.property (e α) hα
    rw [eval₂_at_apply,z,map_zero]
  rw [eq_div_iff hn, mul_comm, ← point_poly e α hα (d : K[X]), ← map_mul,
      fraction, IsLocalization.mk'_spec',point_poly]

theorem series_fraction (n : K[X]) (d : denominators e) :
    ((d : K[X]) : PowerSeries K) * series e (fraction e n d) = (n : PowerSeries K) := by
  rw [← series_poly e (d : K[X]), ← map_mul, fraction, IsLocalization.mk'_spec',series_poly]

theorem series_fraction_eq (n : K[X]) (d : denominators e) :
    series e (fraction e n d) = (((d : K[X]) : PowerSeries K)⁻¹) * (n : PowerSeries K) := by
  rw [← series_fraction e n d,← mul_assoc,PowerSeries.inv_mul_cancel,one_mul]
  simpa only [Polynomial.constantCoeff_coe] using atZero e d

theorem denom_of_coprime (n d : K[X]) (coprime : IsCoprime n d) (f : ℂ → ℂ)
    (eq : ∀ w : ℂ, ‖w‖ < 1 → d.eval₂ e w * f w = n.eval₂ e w) :
    d ∈ denominators e := by
  intro w hw z
  have nz : n.eval₂ e w = 0 := by rw [← eq w hw,z,zero_mul]
  obtain ⟨a,b,c⟩ := coprime
  have t := congrArg (Polynomial.eval₂RingHom e w) c
  simp only [map_add,map_mul,map_one] at t
  change a.eval₂ e w * n.eval₂ e w + b.eval₂ e w * d.eval₂ e w = 1 at t
  rw [nz,z,mul_zero,mul_zero,add_zero] at t
  exact zero_ne_one t

/-- Continuity extends the equation after clearing the denominator to its zeros. -/
theorem clear_of_quotient (n d : K[X]) (dn : d ≠ 0) (f : ℂ → ℂ)
    (cont : ContinuousOn f {w | ‖w‖ < 1})
    (eq : ∀ w : ℂ, ‖w‖ < 1 → d.eval₂ e w ≠ 0 → f w = n.eval₂ e w / d.eval₂ e w) :
    ∀ w : ℂ, ‖w‖ < 1 → d.eval₂ e w * f w = n.eval₂ e w := by
  let ball : Set ℂ := {w | ‖w‖ < 1}
  let roots : Set ℂ := {w | d.eval₂ e w = 0}
  have finite : roots.Finite := by
    have nd : d.map e ≠ 0 := fun z => dn (Polynomial.map_injective e e.injective (z.trans (Polynomial.map_zero e).symm))
    simpa only [roots,Polynomial.IsRoot,Polynomial.eval_map] using finite_setOfPred_isRoot nd
  have dense : Dense rootsᶜ := by
    have h : Set.univ \ roots = rootsᶜ := by ext x; simp
    rw [← h]
    exact dense_univ.sdiff_finite finite
  have openBall : IsOpen ball := isOpen_lt continuous_norm continuous_const
  intro w hw
  have cl : w ∈ closure (ball \ roots) :=
    openBall.inter_closure ⟨hw,dense w⟩
  let _ : Filter.NeBot (nhdsWithin w (ball \ roots)) := mem_closure_iff_nhdsWithin_neBot.mp cl
  have ev : (fun x => d.eval₂ e x * f x) =ᶠ[nhdsWithin w (ball \ roots)] fun x => n.eval₂ e x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_comm _ _).trans ((eq_div_iff hx.2).mp (eq x hx.1 hx.2))
  have fd : ContinuousWithinAt (fun x => d.eval₂ e x * f x) (ball \ roots) w :=
    (d.continuous_eval₂ e).continuousWithinAt.mul ((cont w hw).mono Set.sdiff_subset)
  have fn : ContinuousWithinAt (fun x => n.eval₂ e x) (ball \ roots) w :=
    (n.continuous_eval₂ e).continuousWithinAt
  exact tendsto_nhds_unique fd (Filter.Tendsto.congr' ev.symm fn)

theorem regular_of_quotient (n d : K[X]) (dn : d ≠ 0) (coprime : IsCoprime n d)
    (f : ℂ → ℂ) (cont : ContinuousOn f {w | ‖w‖ < 1})
    (eq : ∀ w : ℂ, ‖w‖ < 1 → d.eval₂ e w ≠ 0 → f w = n.eval₂ e w / d.eval₂ e w) :
    d ∈ denominators e :=
  denom_of_coprime e n d coprime f (clear_of_quotient e n d dn f cont eq)

theorem realize (n d : K[X]) (dn : d ≠ 0) (coprime : IsCoprime n d)
    (f : ℂ → ℂ) (cont : ContinuousOn f {w | ‖w‖ < 1})
    (eq : ∀ w : ℂ, ‖w‖ < 1 → d.eval₂ e w ≠ 0 → f w = n.eval₂ e w / d.eval₂ e w)
    (F : PowerSeries K) (formal : (d : PowerSeries K) * F = (n : PowerSeries K)) :
    ∃ r : Regular e, series e r = F ∧
      ∀ (α : K) (hα : ‖e α‖ < 1), e (point e α hα r) = f (e α) := by
  let den : denominators e := ⟨d, regular_of_quotient e n d dn coprime f cont eq⟩
  refine ⟨fraction e n den, ?_, ?_⟩
  · have u : IsUnit (d : PowerSeries K) := PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (by simpa only [constantCoeff_coe] using atZero e den))
    exact u.mul_left_cancel (by rw [formal]; exact series_fraction e n den)
  · intro α hα
    rw [point_fraction, map_div₀, eq _ hα (den.property _ hα)]
    change e (n.eval α) / e (d.eval α) = n.eval₂ e (e α) / d.eval₂ e (e α)
    rw [eval₂_at_apply, eval₂_at_apply]

open MvPolynomial in
/-- The family of rational remainders is fixed before the choice of point or relation. -/
theorem liftdegree {I J : Type} [Fintype J] (M : I → J → K) (r : I → Regular e)
    (g : J → PowerSeries K) (f : I → PowerSeries K)
    (formal : ∀ i, f i = (∑ j, algebraMap K (PowerSeries K) (M i j) * g j) + series e (r i))
    (α : K) (hα : ‖e α‖ < 1) (y : J → ℂ)
    (ind : letI : Algebra K ℂ := e.toAlgebra; AlgebraicIndependent K y)
    (P : MvPolynomial I K) (rel : eval₂Hom e (fun i => (∑ j, e (M i j) * y j) +
      e (point e α hα (r i))) P = 0) :
    let Q : MvPolynomial I (Regular e) := MvPolynomial.aeval (fun i => MvPolynomial.X i +
      MvPolynomial.C (algebraMap K (Regular e) (point e α hα (r i)) - r i)) P
    MvPolynomial.map (point e α hα).toRingHom Q = P ∧ Q.totalDegree = P.totalDegree ∧
    homogeneousComponent P.totalDegree Q = MvPolynomial.map (algebraMap K (Regular e))
      (homogeneousComponent P.totalDegree P) ∧ eval₂Hom (series e).toRingHom f Q = 0 := by
  let _ : Algebra K ℂ := e.toAlgebra
  obtain ⟨spec,deg,top,_⟩ := Lift.liftdegree (point e α hα) y ind M r P rel
  refine ⟨spec,deg,top,?_⟩
  have hh := Lift.liftEval (series e) y ind M (fun i => point e α hα (r i)) r P rel g
  simpa only [← formal] using hh

/-- The same tuple of residues represents the formal and analytic remainders. -/
theorem realizeFamily {I : Type} (n d : I → K[X]) (F : I → PowerSeries K) (v : I → ℂ → ℂ)
    (dn : ∀ i, d i ≠ 0) (coprime : ∀ i, IsCoprime (n i) (d i))
    (cont : ∀ i, ContinuousOn (v i) {w | ‖w‖ < 1})
    (eq : ∀ i w, ‖w‖ < 1 → (d i).eval₂ e w ≠ 0 →
      v i w = (n i).eval₂ e w / (d i).eval₂ e w)
    (formal : ∀ i, (d i : PowerSeries K) * F i = (n i : PowerSeries K)) :
    ∃ r : I → Regular e, (∀ i, series e (r i) = F i) ∧
      ∀ (α : K) (hα : ‖e α‖ < 1) i, e (point e α hα (r i)) = v i (e α) := by
  choose r series_eq value_eq using fun i =>
    realize e (n i) (d i) (dn i) (coprime i) (v i) (cont i) (eq i) (F i) (formal i)
  exact ⟨r, series_eq, fun α hα i => value_eq i α hα⟩

end I4Base.Disc
