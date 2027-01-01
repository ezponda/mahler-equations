import Core.Return154
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
noncomputable section
namespace II155
open Polynomial
variable {K A B : Type} [Field K] [Field A] [Field B]
theorem preimageRoot [IsAlgClosed A] (f : A →+* B) (p : Polynomial A) (hn : p ≠ 0)
    (x : B) (hx : p.eval₂ f x = 0) : ∃ a, f a = x := by
  have h := (mem_roots ((Polynomial.map_ne_zero_iff f.injective).mpr hn)).mpr
    (show (p.map f).IsRoot x by rw [IsRoot.def,eval_map]; exact hx)
  rw [(IsAlgClosed.splits p).roots_map] at h
  obtain ⟨y,_,e⟩ := Multiset.mem_map.mp h
  exact ⟨y,e⟩

theorem extendAux [Algebra K A] [Algebra.IsAlgebraic K A] [IsAlgClosed B]
    (i : K →+* B) : ∃ g : A →+* B, ∀ x, g (algebraMap K A x) = i x := by
  let := i.toAlgebra
  exact ⟨(IsAlgClosed.lift : A →ₐ[K] B).toRingHom, fun x =>
    (IsAlgClosed.lift : A →ₐ[K] B).commutes x⟩


theorem extendAuto [Algebra K A] [Algebra.IsAlgebraic K A] [IsAlgClosed A]
    (f : K →+* K) (alg : ∀ x, ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ f x = 0) :
    ∃ g : A ≃+* A, ∀ x, g (algebraMap K A x) = algebraMap K A (f x) := by
  let i := algebraMap K A
  obtain ⟨g,hg⟩ := extendAux (A:=A) (i.comp f)
  have e : g.comp i = i.comp f := RingHom.ext hg
  have inv : ∀ x, ∃ y, g y = i x := by
    intro x
    obtain ⟨p,hp,h⟩ := alg x
    apply preimageRoot g (p.map i) ((Polynomial.map_ne_zero_iff i.injective).mpr hp)
    rw [eval₂_map,e,← hom_eval₂, h,map_zero]
  choose y hy using inv
  let r : K →+* A :=
    { toFun := y
      map_one' := g.injective (by simp [hy])
      map_zero' := g.injective (by simp [hy])
      map_add' := fun a b => g.injective (by simp [hy])
      map_mul' := fun a b => g.injective (by simp [hy]) }
  have er : g.comp r = i := RingHom.ext hy
  have sur : Function.Surjective g := by
    intro z
    obtain ⟨p,hp,h⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=K) z
    apply preimageRoot g (p.map r) ((Polynomial.map_ne_zero_iff r.injective).mpr hp)
    rw [eval₂_map,er]
    exact h
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,sur⟩,hg⟩

theorem frac (C : Type) [Field C] (q : ℕ) (hq : 2 ≤ q) :
    ∃ f : FractionRing (PowerSeries C) →+* FractionRing (PowerSeries C),
    ∀ y, f (algebraMap (PowerSeries C) _ y) =
      algebraMap (PowerSeries C) _ (PowerSeries.expand q (by omega) y) := by
  let i := algebraMap (PowerSeries C) (FractionRing (PowerSeries C))
  let p := (PowerSeries.expand (R:=C) q (by omega)).toRingHom
  have inj : Function.Injective (i.comp p) := by
    refine (IsFractionRing.injective (PowerSeries C) (FractionRing (PowerSeries C))).comp (show Function.Injective p from ?_)
    intro x y h
    change PowerSeries.expand q _ x = PowerSeries.expand q _ y at h
    ext n
    simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (q*n)) h
  exact ⟨IsFractionRing.lift inj,fun y => IsFractionRing.lift_algebraMap inj y⟩
