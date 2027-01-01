import Exact.Targets

/-! Reciprocal specialization. Multiply by b^x and use the exact lattice
b^w ℤ for the prefix instead of shifting the cut by half the window. -/
noncomputable section
namespace ArticleI
open Finset
variable {b w x M : ℕ} {z : ℕ → ℂ}

def reciprocalTerm (b : ℕ) (z : ℕ → ℂ) (i : ℕ) := z i / (b : ℂ)^i

theorem windowPrefix (hb : 2 ≤ b) (hw : w ≤ x)
    (left : ∀ i, x-w ≤ i → i < x → z i = 0)
    (clear : ∀ i < x-w, ∃ k : ℤ, (M : ℂ)*z i = k) :
    ∃ I : ℤ, ((M : ℂ)*b^x)*(∑ i ∈ range x, reciprocalTerm b z i) = b^w*(I : ℂ) := by
  classical
  have bn : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ex (i : ℕ) : ∃ k : ℤ, i < x-w → (M : ℂ)*z i = k := by
    by_cases h : i < x-w
    · obtain ⟨k,e⟩ := clear i h
      exact ⟨k,fun _ => e⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  choose k h using ex
  have cut : ∑ i ∈ range x, reciprocalTerm b z i =
      ∑ i ∈ range (x-w), reciprocalTerm b z i := by
    symm
    apply sum_subset (range_mono (Nat.sub_le x w))
    intro i hi lo
    simp only [mem_range] at hi lo
    simp [reciprocalTerm,left i (by omega) hi]
  refine ⟨∑ i ∈ range (x-w), k i * (b : ℤ)^(x-w-i),?_⟩
  rw [cut,mul_sum,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,← h i lt,reciprocalTerm]
  have e : (b : ℂ)^x = b^w * b^(x-w-i) * b^i := by
    rw [← pow_add,← pow_add,show w+(x-w-i)+i=x by omega]
  rw [e]
  field_simp

theorem scaledTail {I : ℤ} (hb : 2 ≤ b) (zero : HasSum (reciprocalTerm b z) 0)
    (eq : ((M : ℂ)*b^x)*(∑ i ∈ range x, reciprocalTerm b z i) = (b : ℂ)^w*(I : ℂ))
    (J : ℂ) {a : ℕ → ℂ} {Y : ℂ} (sample : HasSum (reciprocalTerm b a) Y) :
    HasSum (fun n => (M : ℂ) * (z (x+n) - J*a n) / (b : ℂ)^n)
      (-(b : ℂ)^w * (I : ℂ) - M*J*Y) := by
  have bn : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have t := (((hasSum_nat_add_iff' x).mpr zero).mul_left ((M : ℂ)*b^x)).sub
    (sample.mul_left ((M : ℂ)*J))
  rw [zero_sub,mul_neg,eq,← neg_mul] at t
  apply t.congr_fun
  intro n
  unfold reciprocalTerm
  rw [add_comm n x,pow_add]
  field_simp

theorem windowNonzero (hb : 2 ≤ b) (hw : w ≤ x)
    (left : ∀ i, x-w ≤ i → i < x → z i = 0)
    (clear : ∀ i < x-w, ∃ k : ℤ, (M : ℂ)*z i = k)
    {J : ℂ} {a : ℕ → ℂ} {Y : ℂ} (sample : HasSum (reciprocalTerm b a) Y)
    (right : ∀ n ≤ w, z (x+n) = J*a n)
    {g : ℕ → ℝ} {E : ℝ} (tail : HasSum (fun n => g (n+(w+1))) E)
    (bound : ∀ n > w, ‖(M : ℂ)*(z (x+n)-J*a n)/(b : ℂ)^n‖ ≤ g n)
    (lower : E < ‖(M : ℂ)*J*Y‖)
    (upper : ‖(M : ℂ)*J*Y‖ + E < (b : ℝ)^w) :
    ¬ HasSum (reciprocalTerm b z) 0 := by
  intro zero
  obtain ⟨I,eq⟩ := windowPrefix hb hw left clear
  have t := (hasSum_nat_add_iff' (w+1)).mpr (scaledTail hb zero eq J sample)
  rw [sum_eq_zero (fun i hi => by
    rw [right i (by have := mem_range.mp hi;omega),sub_self,mul_zero,zero_div]),sub_zero] at t
  have err := t.norm_le_of_bounded tail (fun i => bound _ (by omega))
  by_cases e : I = 0
  · rw [e,Int.cast_zero,mul_zero,zero_sub,norm_neg] at err
    exact (not_lt.mpr err) lower
  have hi : (1:ℝ) ≤ ‖(I : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs e
  have u := norm_sub_norm_le (-(b : ℂ)^w*(I : ℂ)) ((M : ℂ)*J*Y)
  rw [norm_mul,norm_neg,norm_pow,Complex.norm_natCast] at u
  have k := le_mul_of_one_le_right (show (0:ℝ) ≤ (b:ℝ)^w by positivity) hi
  linarith
end ArticleI
