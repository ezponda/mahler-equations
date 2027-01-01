import RayRelativeIndependence
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Exact.Cyclotomic

/-! From independent one-variable formal blocks to independence over
the algebraic closure of the prescribed rational function field in the
multivariate germ field. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 120000
set_option linter.style.haveILetI false

theorem rayActualFunctionalIndependence {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (x : ∀ i, J i → Series) (conv : ∀ i j, Converges (x i j))
    (ind : ∀ i, AlgebraicIndependent K (fun j : Option (J i) => j.elim PowerSeries.X (x i)))
    (ξ : I → ℂ) (inside : ∀ i, ‖ξ i‖ < 1) :
    let G := rayAnalyticGermRing ξ
    let F := FractionRing (MvPolynomial I K)
    let E := FractionRing G
    letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
    let A := algebraicClosure F E
    letI : Algebra A E := A.toAlgebra
    AlgebraicIndependent A (fun j : Σ i, J i =>
      algebraMap G E (raySeparateGerm ξ inside j.1 (x j.1 j.2) (conv j.1 j.2))) := by
  classical
  dsimp only
  let G := rayAnalyticGermRing ξ
  let R := MvPolynomial I K
  let F := FractionRing R
  let E := FractionRing G
  let p := rayGermPolynomialRingHom ξ
  let GMap := algebraMap G E
  let c : K →+* G := p.comp C
  letI : Algebra K E := (GMap.comp c).toAlgebra
  letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
  let A := algebraicClosure F E
  letI : Algebra A E := A.toAlgebra
  let f (i : I) (j : Option (J i)) : Series := j.elim PowerSeries.X (x i)
  have cv (i : I) (j : Option (J i)) : Converges (f i j) := by
    cases j with
    | none => simpa only [f, Option.elim_none, Polynomial.coe_X] using (convPoly Polynomial.X)
    | some j => exact conv i j
  let g (j : Σ i, Option (J i)) := raySeparateGerm ξ inside j.1 (f j.1 j.2) (cv j.1 j.2)
  have li : AlgebraicIndependent K (GMap ∘ g) := by
    have injective := raySeparateAlgebraicGerms f cv ind ξ inside
    have mapEq : (aeval (R := K) (GMap ∘ g)).toRingHom = GMap.comp (eval₂Hom c g) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change (aeval (R := K) (GMap ∘ g)) (C a) = GMap ((eval₂Hom c g) (C a))
        rw [aeval_C, eval₂Hom_C]
        rfl
      · intro j
        simp
    change Function.Injective (aeval (R := K) (GMap ∘ g)).toRingHom
    rw [mapEq]
    exact (IsFractionRing.injective G E).comp injective
  let coord (i : I) := GMap (p (X i))
  let v (j : Σ i, J i) := GMap (raySeparateGerm ξ inside j.1 (x j.1 j.2) (conv j.1 j.2))
  let j₀ : (Σ i, J i) ⊕ I → Σ i, Option (J i) := Sum.elim (fun s => ⟨s.1, some s.2⟩) (fun i => ⟨i, none⟩)
  have jInj : Function.Injective j₀ := by
    rintro (⟨i,a⟩|i) (⟨k,b⟩|k) eq
    · have h : i = k := congrArg Sigma.fst eq
      subst k
      have h : a = b := Option.some.inj (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
      subst b
      rfl
    · have h : i = k := congrArg Sigma.fst eq
      subst k
      exact (Option.some_ne_none _ (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)).elim
    · have h : i = k := congrArg Sigma.fst eq
      subst k
      exact (Option.some_ne_none _ (eq_of_heq (Sigma.mk.inj_iff.mp eq).2).symm).elim
    · exact congrArg Sum.inr (congrArg Sigma.fst eq)
  have coords (i : I) : g ⟨i,none⟩ = p (X i) := by
    apply Subtype.val_injective
    change Germ.ofFun (fun z => rayAnalyticSum PowerSeries.X (z i)) =
      Germ.ofFun (fun z => eval₂ embed z (X i))
    exact congrArg Germ.ofFun (funext fun z => (rayAnalyticSum_X _).trans (eval₂_X _ _ _).symm)
  have exactList : (GMap ∘ g) ∘ j₀ = Sum.elim v coord := by
    funext j
    cases j with
    | inl a => rfl
    | inr i => exact congrArg GMap (coords i)
  have joint : AlgebraicIndependent K (Sum.elim v coord) := exactList ▸ li.comp j₀ jInj
  have evaluation (P : R) : algebraMap F E (algebraMap R F P) = aeval coord P := by
    have read : algebraMap F E (algebraMap R F P) = GMap (p P) := by
      change rayGermFunctionField ξ (algebraMap R F P) = _
      exact IsLocalization.lift_eq _ P
    rw [read]
    have comp : GMap.comp p = (aeval coord : R →ₐ[K] E).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change GMap (p (C a)) = aeval coord (C a)
        rw [aeval_C]
        rfl
      · intro i
        change GMap (p (X i)) = aeval coord (X i)
        exact (aeval_X coord i).symm
    exact DFunLike.congr_fun comp P
  have base := rayRelativeIndependence coord v evaluation joint
  haveI : IsScalarTower F A E := A.isScalarTower_mid
  exact base.extendScalars A

end ArticleI.Manuscript
