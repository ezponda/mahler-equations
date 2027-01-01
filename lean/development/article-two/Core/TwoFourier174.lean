import Core.Two174
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section
namespace II174
open Finset
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]
def proj (Q : ℕ) (ζ : C) (τ : Ω ≃ₐ[C] Ω) (y : Ω) (j : ℕ) :=
  ∑ i ∈ Finset.range Q, algebraMap C Ω ((ζ^j)⁻¹ ^ i) * (τ^i) y

variable {Q : ℕ} {ζ : C} (hζ : IsPrimitiveRoot ζ Q) (hQ : (Q : C) ≠ 0)
    (τ : Ω ≃ₐ[C] Ω) (y : Ω)

include hζ hQ in
theorem proj_eigen (hy : (τ^Q) y = y) (j : ℕ) :
    τ (proj Q ζ τ y j) = (algebraMap C Ω ζ)^j * proj Q ζ τ y j := by
  have pos : 0 < Q := Nat.pos_of_ne_zero (fun e => hQ (by rw [e,Nat.cast_zero]))
  have nz := pow_ne_zero j (hζ.ne_zero pos.ne')
  let f (i : ℕ) := algebraMap C Ω ((ζ^j)⁻¹ ^ i) * (τ^i) y
  have step (i : ℕ) : τ (f i) = (algebraMap C Ω ζ)^j * f (i+1) := by
    unfold f
    rw [map_mul,τ.commutes,pow_succ' τ,pow_succ' ((ζ^j)⁻¹),map_mul,← mul_assoc,← mul_assoc,
        ← map_pow,← map_mul,mul_inv_cancel₀ nz,map_one,one_mul]
    rfl
  have last : f Q = f 0 := by
    unfold f
    rw [hy,inv_pow,← pow_mul,mul_comm j Q,pow_mul,hζ.pow_eq_one,one_pow,inv_one,pow_zero]
    rfl
  have eq := Finset.sum_range_succ' f Q
  rw [Finset.sum_range_succ,last] at eq
  unfold proj
  change τ (∑ i ∈ range Q, f i) = _ * (∑ i ∈ range Q, f i)
  rw [map_sum]
  simp only [step,← Finset.mul_sum,add_right_cancel eq]

include hζ hQ in
theorem proj_sum : ∑ j ∈ Finset.range Q, proj Q ζ τ y j = algebraMap C Ω (Q:C) * y := by
  have pos : 0 < Q := Nat.pos_of_ne_zero (fun e => hQ (by rw [e,Nat.cast_zero]))
  unfold proj
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr pos)]
  · simp
  intro i hi ne
  have nz : (ζ^i)⁻¹ ≠ 1 := by
    rw [Ne,inv_eq_one,hζ.pow_eq_one_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (Finset.mem_range.mp hi)
  have hz : ∑ j ∈ range Q, ((ζ^i)⁻¹)^j = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
    rw [geom_sum_mul,zero_mul,inv_pow,← pow_mul,mul_comm i Q,pow_mul,hζ.pow_eq_one,
      one_pow,inv_one,sub_self]
  have e (j : ℕ) : (ζ^j)⁻¹ ^ i = (ζ^i)⁻¹ ^ j := by rw [inv_pow,inv_pow,← pow_mul,← pow_mul,mul_comm]
  simp only [e,← Finset.sum_mul,← map_sum,hz,map_zero,zero_mul]

end II174
