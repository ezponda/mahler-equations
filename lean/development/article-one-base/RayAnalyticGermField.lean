import RayAnalyticRealization
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext

/-! The coefficient field for a lifted relation is a subfield of
the fraction field of analytic germs at the prescribed point. -/
namespace ArticleI.Manuscript

open Filter Metric MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

def rayAnalyticGermRing {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (ξ : X) :
    Subring (Germ (𝓝 ξ) ℂ) where
  carrier := {g | ∃ f : X → ℂ, AnalyticAt ℂ f ξ ∧ Germ.ofFun f = g}
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f+g, hf.add hg, Germ.coe_add f g⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f*g, hf.mul hg, Germ.coe_mul f g⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩

noncomputable def rayAnalyticGermOf {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : X) (f : X → ℂ) (analytic : AnalyticAt ℂ f ξ) : rayAnalyticGermRing ξ :=
  ⟨Germ.ofFun f, f, analytic, rfl⟩

instance rayAnalyticGermRing_noZeroDivisors {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (ξ : X) :
    NoZeroDivisors (rayAnalyticGermRing ξ) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩ eq
    by_cases zero : ∀ᶠ z in 𝓝 ξ, f z = 0
    · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr zero))
    · right
      have prod : ∀ᶠ z in 𝓝 ξ, f z * g z = 0 := by
        apply Germ.coe_eq.mp
        change Germ.ofFun (f*g) = Germ.ofFun (0 : X → ℂ)
        rw [Germ.coe_mul]
        exact congrArg Subtype.val eq
      obtain ⟨r, hr, good⟩ := Metric.mem_nhds_iff.mp
        (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and prod))
      have near : ∀ᶠ z in 𝓝 ξ, z ∈ ball ξ r := ball_mem_nhds ξ hr
      have somewhere : ∃ z ∈ ball ξ r, f z ≠ 0 := by
        by_contra! h
        exact zero (near.mono h)
      obtain ⟨z, hz, fn⟩ := somewhere
      have atZ : ∀ᶠ y in 𝓝 z, g y = 0 := by
        filter_upwards [isOpen_ball.mem_nhds hz,
          ((good hz).1.continuousAt.eventually_ne fn)] with y hy fy
        exact (mul_eq_zero.mp (good hy).2.2).resolve_left fy
      have global := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun y hy => (good hy).2.1) analyticOnNhd_const (convex_ball ξ r).isPreconnected hz atZ
      exact Subtype.ext (Germ.coe_eq.mpr (near.mono global))

instance rayAnalyticGermRing_isDomain {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (ξ : X) :
    IsDomain (rayAnalyticGermRing ξ) := NoZeroDivisors.to_isDomain _

theorem rayPolynomialAnalyticAt {I : Type} [Fintype I] (P : MvPolynomial I K) (z : I → ℂ) :
    AnalyticAt ℂ (fun u => eval₂ embed u P) z := by
  have compose : AnalyticAt ℂ (fun u : I → ℂ => (u,(0 : ℂ))) z := analyticAt_id.prod analyticAt_const
  exact (rayOrbitPolynomial_graph_analytic P (z,0)).comp
    (f := fun u : I → ℂ => (u,(0 : ℂ))) (x := z) compose

noncomputable def rayGermPolynomialRingHom {I : Type} [Fintype I] (ξ : I → ℂ) :
    MvPolynomial I K →+* rayAnalyticGermRing ξ where
  toFun P := rayAnalyticGermOf ξ (fun u => eval₂ embed u P) (rayPolynomialAnalyticAt P ξ)
  map_zero' := by apply Subtype.ext; exact congrArg Germ.ofFun (funext fun u => eval₂_zero _ _)
  map_one' := by apply Subtype.ext; exact congrArg Germ.ofFun (funext fun u => eval₂_one _ _)
  map_add' P Q := by
    apply Subtype.ext
    change Germ.ofFun (fun u => eval₂ embed u (P+Q)) =
      Germ.ofFun (fun u => eval₂ embed u P) + Germ.ofFun (fun u => eval₂ embed u Q)
    rw [← Germ.coe_add]
    exact congrArg Germ.ofFun (funext fun u => eval₂_add embed u)
  map_mul' P Q := by
    apply Subtype.ext
    change Germ.ofFun (fun u => eval₂ embed u (P*Q)) =
      Germ.ofFun (fun u => eval₂ embed u P) * Germ.ofFun (fun u => eval₂ embed u Q)
    rw [← Germ.coe_mul]
    exact congrArg Germ.ofFun (funext fun u => eval₂_mul embed u)

theorem rayGermPolynomialRingHom_injective {I : Type} [Fintype I] (ξ : I → ℂ) :
    Function.Injective (rayGermPolynomialRingHom ξ) := by
  apply (injective_iff_map_eq_zero _).2
  intro P zero
  have vanish : ∀ᶠ z in 𝓝 ξ, eval₂ embed z P = 0 :=
    Germ.coe_eq.mp (congrArg Subtype.val zero)
  have ident : (fun z => eval₂ embed z P) = (0 : (I → ℂ) → ℂ) :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => rayPolynomialAnalyticAt P z)
      analyticOnNhd_const vanish
  apply MvPolynomial.map_injective _ embed.injective
  apply MvPolynomial.funext
  intro z
  rw [map_zero, map_zero, MvPolynomial.eval_map]
  exact congrFun ident z

noncomputable def rayGermFunctionField {I : Type} [Fintype I] (ξ : I → ℂ) :
    FractionRing (MvPolynomial I K) →+* FractionRing (rayAnalyticGermRing ξ) :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I K))
    (g := (algebraMap (rayAnalyticGermRing ξ) (FractionRing (rayAnalyticGermRing ξ))).comp
      (rayGermPolynomialRingHom ξ)) fun P => by
        apply isUnit_iff_ne_zero.mpr
        intro zero
        apply (mem_nonZeroDivisors_iff_ne_zero.mp P.property)
        apply rayGermPolynomialRingHom_injective ξ
        apply IsFractionRing.injective (rayAnalyticGermRing ξ) (FractionRing (rayAnalyticGermRing ξ))
        simpa only [RingHom.comp_apply, map_zero] using zero

end ArticleI.Manuscript
