import Core.Rigid145
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
namespace II146
open Polynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K] {x v : K}
theorem moving (hx : Transcendental F x) (R : Subalgebra F K)
    (τ : K →ₐ[R] K) {q : ℕ} (hq : 1 < q) (e : τ x = x^q) :
    Transcendental R x := by
  classical
  rintro ⟨P,hP,h⟩
  have roots (n : ℕ) : x^(q^n) ∈ P.aroots K := by
    refine mem_aroots.mpr ⟨hP,?_⟩
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ',pow_mul,← e,← map_pow,aeval_algHom_apply,ih,map_zero]
  let S := (P.aroots K).toFinset
  let f : ℕ → S := fun n => ⟨_,Multiset.mem_toFinset.mpr (roots n)⟩
  have inj : Function.Injective f := by
    intro m n hmn
    have d : x^(q^m) = x^(q^n) := congrArg Subtype.val hmn
    have r : (X : F[X])^(q^m) = X^(q^n) :=
      (transcendental_iff_injective.mp hx) (by simpa using d)
    have l := congrArg natDegree r
    simp only [natDegree_X_pow] at l
    exact (pow_right_strictMono₀ hq).injective l
  haveI := Finite.of_injective f inj
  exact _root_.not_finite (α := ℕ)
theorem exchange (hx : Transcendental F x) (alg : IsAlgebraic (Algebra.adjoin F {x}) v)
    (t : Transcendental (Algebra.adjoin F {v}) x) : IsAlgebraic F v := by
  by_contra hv
  have ne : x ≠ v := by
    intro h
    subst v
    exact t (isAlgebraic_algebraMap (⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩ : Algebra.adjoin F {x}))
  have s : AlgebraicIndepOn F id ({v} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨v,rfl⟩ : ({v} : Set K))).mpr hv
  have u := s.insert (i := x) (by rw [Set.image_id]; exact t)
  rw [Set.pair_comm,AlgebraicIndepOn.insert_iff (by simpa using ne.symm)] at u
  have w := u.2
  rw [Set.image_id] at w
  exact w alg
