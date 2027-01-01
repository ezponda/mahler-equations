import Core.Labels153
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
namespace II154
open Finset
theorem euler {K : Type} [Field K] [CharZero K] (J : ℕ) :
    ∃ A : ℕ → Fin (J+1) → K,
      (∀ a ≤ J, ∀ n : ℕ, (n:K)^a = ∑ i, A a i * (n.choose i.val : K)) ∧
      ∀ a ≤ J, ∃ c : Fin (J+1) → K, ∀ b ≤ J, (∑ i, A b i * c i) = if b = a then 1 else 0 := by
  let A (a : ℕ) (i : Fin (J+1)) : K := (Nat.stirlingSecond a i.val : K) * (i.val.factorial : K)
  refine ⟨A,?_,?_⟩
  · intro a ha n
    have e : n^a = ∑ k ∈ range (J+1), Nat.stirlingSecond a k * n.descFactorial k := by
      exact (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n a).trans (sum_subset
        (range_mono (Nat.succ_le_succ ha)) (fun k _ hk => by
          rw [Nat.stirlingSecond_eq_zero_of_lt (by simp only [mem_range] at hk; omega),zero_mul]))
    rw [← Nat.cast_pow,e,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [A,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc]
  · let M : Matrix (Fin (J+1)) (Fin (J+1)) K := fun a => A a.val
    have lower : M.IsLowerTriangular := by
      intro i k h
      change i.val < k.val at h
      simp only [M,A,Nat.stirlingSecond_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
    have det : IsUnit M.det := by
      rw [Matrix.det_of_isLowerTriangular M lower,isUnit_iff_ne_zero]
      apply prod_ne_zero_iff.mpr
      intro i _
      simp only [M,A,Nat.stirlingSecond_self,Nat.cast_one,one_mul]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    intro a ha
    let j : Fin (J+1) := ⟨a,by omega⟩
    refine ⟨fun i => M⁻¹ i j,fun b hb => ?_⟩
    let r : Fin (J+1) := ⟨b,by omega⟩
    change (∑ i, M r i * M⁻¹ i j) = _
    rw [← Matrix.mul_apply,M.mul_nonsing_inv det,Matrix.one_apply]
    simp only [Fin.ext_iff,r,j]
