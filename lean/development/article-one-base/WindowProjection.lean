import Mathlib.LinearAlgebra.Vandermonde

/-! Exact interpolation inside each unit class of the window multiplier. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset Matrix Polynomial
open scoped Classical

variable {F A : Type} [Field F]

/-- Independently interpolate in each residue class, using any distinct
samples in that class. The coefficient functional on classes is arbitrary. -/
theorem projectionWeights (D : ℕ) (k : Fin (D+1)) (u : A → Fin (D+1) → F)
    (distinct : ∀ a, Function.Injective (u a)) (classWeight : A → F) :
    ∃ l : A → Fin (D+1) → F, ∀ a e, e ≤ D →
      ∑ i, l a i * (u a i)^e = if e = k.val then classWeight a else 0 := by
  have solve (a : A) : ∃ l : Fin (D+1) → F, ∀ e : Fin (D+1),
      ∑ i, l i * (u a i)^e.val = if e.val = k.val then classWeight a else 0 := by
    let V := (vandermonde (u a)).transpose
    have nonzero : V.det ≠ 0 := by
      rw [det_transpose]
      exact det_vandermonde_ne_zero_iff.mpr (distinct a)
    let : Invertible V := invertibleOfIsUnitDet V (isUnit_iff_ne_zero.mpr nonzero)
    obtain ⟨l,hl⟩ := mulVec_surjective_of_invertible V
      (fun e => if e.val = k.val then classWeight a else 0)
    refine ⟨l,fun e => ?_⟩
    simpa [V, mulVec,dotProduct,vandermonde_apply,mul_comm] using congrFun hl e
  choose l hl using solve
  exact ⟨l,fun a e he => hl a ⟨e,by omega⟩⟩

variable [Fintype A]

/-- The weights recover the selected coefficient before any specialization
in the ray variables. -/
theorem interpolateClasses (D : ℕ) (k : Fin (D+1))
    (u l : A → Fin (D+1) → F) (classWeight : A → F)
    (mom : ∀ a e, e ≤ D → ∑ i, l a i * (u a i)^e = if e = k.val then classWeight a else 0)
    (P : A → Polynomial F) (degree : ∀ a, (P a).natDegree ≤ D) :
    ∑ a, ∑ i, l a i * (P a).eval (u a i) = ∑ a, classWeight a * (P a).coeff k := by
  apply sum_congr rfl
  intro a _
  have ev (i : Fin (D+1)) :
      (P a).eval (u a i) = ∑ e ∈ (P a).support, (P a).coeff e * (u a i)^e := by
    rw [Polynomial.eval_eq_sum]
    rfl
  simp_rw [ev,mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (l a _) ((P a).coeff _), ← mul_sum]
  have hm (e : ℕ) (he : e ∈ (P a).support) : e ≤ D :=
    (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp he)).trans (degree a)
  rw [sum_congr rfl (fun e he => congrArg (fun z => (P a).coeff e * z) (mom a e (hm e he)))]
  simp only [mul_ite,mul_zero, sum_ite_eq']
  by_cases hk : k.val ∈ (P a).support
  · simp [hk,mul_comm]
  · have z := Polynomial.notMem_support_iff.mp hk
    simp [hk,z]

end ArticleI.Manuscript
