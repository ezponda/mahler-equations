import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
namespace I4Descenso.Relations
open MvPolynomial Finset
variable {I V : Type*}

theorem descend {E K : Type*} [Field E] [CharZero E] [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Algebra K E] (y : I → E)
    (dep : ¬ AlgebraicIndependent K y) :
    ∃ P : MvPolynomial I ℤ, P ≠ 0 ∧ aeval y P = 0 := by
  by_contra! h
  have int : AlgebraicIndependent ℤ y := algebraicIndependent_iff.mpr fun P eq =>
    by_contra fun nz => h P nz eq
  let _ : Algebra.IsAlgebraic ℤ ℚ := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ x)⟩
  have rat : AlgebraicIndependent ℚ y := int.extendScalars ℚ
  exact dep (rat.extendScalars K)

variable [Fintype V] {E : V → Type*} [∀ v, Field (E v)] [∀ v, CharZero (E v)]

omit [∀ v, CharZero (E v)] in
theorem simultaneous (y : ∀ v, I → E v) (P : V → MvPolynomial I ℤ)
    (nz : ∀ v, P v ≠ 0) (zero : ∀ v, aeval (y v) (P v) = 0) :
    (∏ v, P v) ≠ 0 ∧ ∀ v, aeval (y v) (∏ j, P j) = 0 := by
  classical
  refine ⟨prod_ne_zero_iff.mpr (fun v _ => nz v),?_⟩
  intro v
  rw [map_prod]
  exact prod_eq_zero (mem_univ v) (zero v)

theorem productRelation (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [∀ v, Algebra K (E v)] (y : ∀ v, I → E v)
    (dep : ∀ v, ¬ AlgebraicIndependent K (y v)) :
    ∃ P : MvPolynomial I ℤ, P ≠ 0 ∧ ∀ v, aeval (y v) P = 0 := by
  choose P nz zero using fun v => descend (y v) (dep v)
  exact ⟨_,simultaneous y P nz zero⟩

theorem somewhere (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [∀ v, Algebra K (E v)] (y : ∀ v, I → E v)
    (separate : ∀ P : MvPolynomial I ℤ, P ≠ 0 → ∃ v, aeval (y v) P ≠ 0) :
    ∃ v, AlgebraicIndependent K (y v) := by
  by_contra! dep
  obtain ⟨P,nz,z⟩ := productRelation K y dep
  obtain ⟨v,hv⟩ := separate P nz
  exact hv (z v)
end I4Descenso.Relations

namespace I4Descenso.Relations
open MvPolynomial
variable {I V : Type*}

theorem rationalEval {E : Type*} [Field E] [CharZero E] (y : I → E)
    (P : MvPolynomial I ℤ) :
    aeval y (MvPolynomial.map (Int.castRingHom ℚ) P) = aeval y P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp [hp]

theorem embedded [Fintype V] {E : V → Type*} [∀ v, Field (E v)]
    [∀ v, CharZero (E v)] (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (φ : ∀ v, K →+* E v) (y : ∀ v, I → E v)
    (separate : ∀ P : MvPolynomial I ℤ, P ≠ 0 →
      ∃ v, aeval (y v) (MvPolynomial.map (Int.castRingHom ℚ) P) ≠ 0) :
    ∃ v, let _ := (φ v).toAlgebra
         AlgebraicIndependent K (y v) := by
  let _ : ∀ v, Algebra K (E v) := fun v => (φ v).toAlgebra
  apply somewhere K y
  intro P nz
  obtain ⟨v,hv⟩ := separate P nz
  exact ⟨v,by rwa [rationalEval] at hv⟩
end I4Descenso.Relations
