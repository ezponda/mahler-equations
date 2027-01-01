import RaySeparateAnalyticGerms
import RayAnalyticProducts
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Independent-variable substitution preserves algebraic independence
of the union of lists that are formally independent in their respective
one-variable power series rings. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 4400000

private theorem rayBlockFormalMonomial {S : Type} [Fintype S] (f : S → Series) (a : S →₀ ℕ) :
    aeval f (monomial a (1 : K)) = ∏ j, f j ^ a j := by
  rw [aeval_def, eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun j => pow_zero (f j))]

noncomputable def raySeparateGerm {I : Type} [Fintype I] (ξ : I → ℂ)
    (inside : ∀ i, ‖ξ i‖ < 1) (i : I) (f : Series) (conv : Converges f) : rayAnalyticGermRing ξ :=
  let p : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  rayAnalyticGermOf ξ (fun z => rayAnalyticSum f (z i))
    ((rayAnalyticSum_analyticOnDisc f conv (ξ i) (inside i)).comp
      (f := fun z : I → ℂ => z i) (x := ξ) (p.analyticAt ξ))

theorem raySeparateAlgebraicGerms {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → Series) (conv : ∀ i j, Converges (f i j))
    (independent : ∀ i, AlgebraicIndependent K (f i))
    (ξ : I → ℂ) (inside : ∀ i, ‖ξ i‖ < 1) :
    Function.Injective
      (eval₂Hom ((rayGermPolynomialRingHom ξ).comp C)
        (fun s : Σ i, J i => raySeparateGerm ξ inside s.1 (f s.1 s.2) (conv s.1 s.2))) := by
  classical
  let S := Σ i, J i
  let e : (S →₀ ℕ) ≃ ∀ i, J i →₀ ℕ := Finsupp.sigmaFinsuppEquivPiFinsupp
  let g (s : S) (z : I → ℂ) := rayAnalyticSum (f s.1 s.2) (z s.1)
  let C₀ := (rayGermPolynomialRingHom ξ).comp C
  let E := eval₂Hom C₀ (fun s : S => raySeparateGerm ξ inside s.1 (f s.1 s.2) (conv s.1 s.2))
  change Function.Injective E
  apply (injective_iff_map_eq_zero E).mpr
  intro P vanishes
  let A (i : I) := P.support.image (fun a => e a i)
  let B (i : I) := ↥(A i)
  let M (i : I) (a : B i) : Series := aeval (f i) (monomial a.val (1 : K))
  have cv (i : I) (a : B i) : Converges (M i a) := by
    change Converges (aeval (f i) (monomial a.val (1 : K)))
    rw [rayBlockFormalMonomial]
    exact rayConverges_prod _ _ (fun j => rayConverges_pow (conv i j) _)
  have li (i : I) : LinearIndependent K (M i) := by
    have original := (basisMonomials (J i) K).linearIndependent
    rw [coe_basisMonomials] at original
    exact ((original.map' (aeval (f i)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (independent i))).comp Subtype.val Subtype.val_injective)
  let gather (a : ∀ i, B i) : S →₀ ℕ := e.symm (fun i => (a i).val)
  let split (a : S →₀ ℕ) (ha : a ∈ P.support) : ∀ i, B i :=
    fun i => ⟨e a i, Finset.mem_image_of_mem _ ha⟩
  have gs (a : S →₀ ℕ) (ha : a ∈ P.support) : gather (split a ha) = a := e.symm_apply_apply a
  have sg (a : ∀ i, B i) (ha : gather a ∈ P.support) : split (gather a) ha = a := by
    funext i
    apply Subtype.ext
    exact congrFun (e.apply_symm_apply (fun i => (a i).val)) i
  let L (a : ∀ i, B i) (z : I → ℂ) := ∏ i, rayAnalyticSum (M i (a i)) (z i)
  have near : ∀ᶠ z in 𝓝 ξ, ∀ i, ‖z i‖ < 1 := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const (inside i))
  have expand : Germ.ofFun (l := 𝓝 ξ) (fun z => ∑ a : ∀ i, B i,
      embed (mvCoeff (gather a) P) * L a z) = (E P : Germ (𝓝 ξ) ℂ) := by
    let ρ := Germ.coeRingHom (R := ℂ) (𝓝 ξ)
    let evalAt (z : I → ℂ) := eval₂Hom embed (fun s : S => g s z)
    let funct : MvPolynomial S K →+* ((I → ℂ) → ℂ) :=
      { toFun := fun Q z => evalAt z Q
        map_one' := funext fun z => map_one (evalAt z)
        map_mul' := fun Q R => funext fun z => map_mul (evalAt z) Q R
        map_zero' := funext fun z => map_zero (evalAt z)
        map_add' := fun Q R => funext fun z => map_add (evalAt z) Q R }
    have commutes : ((rayAnalyticGermRing ξ).subtype.comp E) = ρ.comp funct := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, show E (C a) = C₀ a from eval₂Hom_C _ _ _]
        change Germ.ofFun (fun z => eval₂ embed z (C a)) = Germ.ofFun (fun z => eval₂ embed (fun s => g s z) (C a))
        exact congrArg Germ.ofFun (funext fun z => (eval₂_C _ _ _).trans (eval₂_C _ _ _).symm)
      · intro s
        change (rayAnalyticGermRing ξ).subtype (E (MvPolynomial.X s)) = Germ.ofFun (fun z => evalAt z (MvPolynomial.X s))
        rw [show E (MvPolynomial.X s) = raySeparateGerm ξ inside s.1 (f s.1 s.2) (conv s.1 s.2) from eval₂Hom_X' _ _ _]
        apply congrArg Germ.ofFun
        funext z
        change g s z = evalAt z (MvPolynomial.X s)
        exact (eval₂Hom_X' embed (fun t => g t z) s).symm
    rw [show (E P : Germ (𝓝 ξ) ℂ) = Germ.ofFun (fun z => evalAt z P) from DFunLike.congr_fun commutes P]
    apply Germ.coe_eq.mpr
    filter_upwards [near] with z hz
    have read (d : S →₀ ℕ) (hd : d ∈ P.support) :
        evalAt z (monomial d (mvCoeff d P)) = embed (mvCoeff d P) * L (split d hd) z := by
      rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun s => pow_zero (g s z)), Fintype.prod_sigma]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      change (∏ j, rayAnalyticSum (f i j) (z i) ^ d ⟨i,j⟩) =
        rayAnalyticSum (aeval (f i) (monomial (e d i) (1 : K))) (z i)
      rw [rayBlockFormalMonomial, rayAnalyticSum_prod _ _ (fun j => rayConverges_pow (conv i j) _) _ (hz i)]
      exact Finset.prod_congr rfl (fun j _ => (rayAnalyticSum_pow (conv i j) _ _ (hz i)).symm)
    calc
      (∑ a : ∀ i, B i, embed (mvCoeff (gather a) P) * L a z) =
          ∑ a ∈ Finset.univ.filter (fun a => gather a ∈ P.support), embed (mvCoeff (gather a) P) * L a z := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a _ ha
        have hn : gather a ∉ P.support := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [notMem_support_iff.mp hn]
      _ = ∑ a ∈ P.support, evalAt z (monomial a (mvCoeff a P)) := by
        symm
        apply Finset.sum_bij split
        · intro a ha
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [gs a ha]
          exact ha
        · intro a ha b hb eq
          exact (gs a ha).symm.trans ((congrArg gather eq).trans (gs b hb))
        · intro a ha
          have h := (Finset.mem_filter.mp ha).2
          exact ⟨gather a, h, sg a h⟩
        · intro a ha
          rw [gs a ha]
          exact read a ha
      _ = evalAt z P := by
        rw [← map_sum]
        exact congrArg (evalAt z) (as_sum P).symm
  rw [vanishes, Subring.coe_zero] at expand
  have final := raySeparateAnalyticGerms M cv li ξ inside _ expand
  apply MvPolynomial.ext
  intro a
  by_cases ha : a ∈ P.support
  · have key := final (split a ha)
    rw [gs a ha] at key
    exact (map_eq_zero_iff embed embed.injective).mp key
  · simpa only [MvPolynomial.coeff_zero, Finsupp.zero_apply] using notMem_support_iff.mp ha

end ArticleI.Manuscript
