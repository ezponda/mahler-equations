import BandNormRows
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Etale.Field

/-! Detect a transcendental element by differentiating a transcendence
basis and extending the first-order deformation through a separable
algebraic field extension. -/
namespace ArticleI.Manuscript
open MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin

/-- A first-order deformation of one transcendence-basis coordinate
extends through the generated rational field and then through the
separable algebraic extension. The other coordinates may be infinite. -/
theorem bandTranscendentalDerivation {F : Type} [Field F] [Algebra K F]
    (y : F) (hy : Transcendental K y) : ∃ d : Derivation K F F, d y = 1 := by
  have single : AlgebraicIndependent K (fun a : ({y} : Set F) => a.val) :=
    (algebraicIndependent_singleton_iff ⟨y,Set.mem_singleton _⟩).mpr hy
  obtain ⟨s,contains,basis⟩ := exists_isTranscendenceBasis_superset single
  let i : s := ⟨y,contains (Set.mem_singleton _)⟩
  let v : s → F := Subtype.val
  let A := Algebra.adjoin K (Set.range v)
  let R := IntermediateField.adjoin K (Set.range v)
  let B := TrivSqZeroExt F F
  let x (j : s) : B := ⟨v j, if j = i then 1 else 0⟩
  let ev : MvPolynomial s K →ₐ[K] B := aeval x
  let first : B →ₐ[K] F := TrivSqZeroExt.fstHom K F F
  have evFirst : first.comp ev = aeval v := by
    apply MvPolynomial.algHom_ext
    intro j
    change first (aeval x (X j)) = aeval v (X j)
    rw [aeval_X,aeval_X]
    rfl
  let e : MvPolynomial s K ≃ₐ[K] A := basis.1.aevalEquiv
  let f : A →ₐ[K] B := ev.comp e.symm.toAlgHom
  have fFirst (a : A) : (f a).fst = (a : F) := by
    change (first.comp ev) (e.symm a) = (a : F)
    rw [evFirst]
    exact congrArg Subtype.val (e.apply_symm_apply a)
  have unit (a : nonZeroDivisors A) : IsUnit (f a) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,fFirst,isUnit_iff_ne_zero]
    exact Subtype.val_injective.ne (nonZeroDivisors.ne_zero a.property)
  let lift : R →ₐ[K] B := IsLocalization.liftAlgHom unit
  have liftEval (a : A) : lift (algebraMap A R a) = f a := IsLocalization.lift_eq unit a
  have liftFirstHom : first.comp lift = R.val := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change first (lift (algebraMap A R a)) = algebraMap R F (algebraMap A R a)
    rw [liftEval]
    exact fFirst a
  have liftFirst (a : R) : (lift a).fst = (a : F) := AlgHom.congr_fun liftFirstHom a
  let a : A := e (X i)
  have ay : (a : F) = y := by change aeval v (X i) = y; simp [v,i]
  have dy : (lift (algebraMap A R a)).snd = 1 := by
    rw [liftEval]
    change (ev (e.symm (e (X i)))).snd = 1
    rw [e.symm_apply_apply]
    change (aeval x (X i)).snd = 1
    rw [aeval_X]
    simp [x]
  let _ : Algebra R B := lift.toRingHom.toAlgebra
  let projection : B →ₐ[R] F :=
    { toRingHom := first.toRingHom
      commutes' := liftFirst }
  have surj : Function.Surjective projection := fun z => ⟨⟨z,0⟩,rfl⟩
  have nil : IsNilpotent (RingHom.ker projection.toRingHom) :=
    ⟨2,TrivSqZeroExt.kerIdeal_sq F F⟩
  let _ : Algebra.IsAlgebraic R F := basis.isAlgebraic_field
  let _ : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isSeparable R F
  let g : F →ₐ[R] B := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R F) projection surj nil
  have gf (z : F) : (g z).fst = z :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R F) projection surj nil z
  have gK (k : K) : g (algebraMap K F k) = algebraMap K B k := by
    rw [IsScalarTower.algebraMap_apply K R F, g.commutes]
    exact lift.commutes k
  let d : Derivation K F F := Derivation.mk'
    { toFun := fun z => (g z).snd
      map_add' := fun p q => by rw [map_add]; rfl
      map_smul' := fun k z => by
        change (g (k • z)).snd = k • (g z).snd
        rw [Algebra.smul_def,map_mul,gK,TrivSqZeroExt.snd_mul]
        change algebraMap K F k * (g z).snd + 0 * (g z).fst = _
        simp [Algebra.smul_def] }
    (fun p q => by
      change (g (p*q)).snd = _
      rw [map_mul,TrivSqZeroExt.snd_mul,gf,gf]
      simp [smul_eq_mul,mul_comm])
  refine ⟨d,?_⟩
  change (g y).snd = 1
  rw [← ay]
  change (g (algebraMap R F (algebraMap A R a))).snd = 1
  rw [g.commutes]
  exact dy

end ArticleI.Manuscript
