import ArticleOne.I4DescensoTailsAt
namespace I4Descenso
open NumberField Real Finset
open PowerSeries (coeff)
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {E : Type*} [NormedField E] [CharZero E]
  {x w d k : ℕ} {Z A : PS} {Λ : ℝ}

/-- The window and the prefix lift are independent of the places where
coefficient bounds are known. -/
structure PrefixWindow (Z A : PS) (x w d k : ℕ) (Λ : ℝ) : Prop where
  copy : Copies x w Z A
  width : 0 < w
  gap : w < x
  clear : ∀ n < x-w, ∃ z : ℤ, (z:ℚ) = d*coeff n Z
  pos : 0 < d
  one : 1 ≤ Λ
  size : log x ≤ Λ
  denom : log d ≤ Λ

theorem Packet.window (h : Packet K Z A x w d k Λ) : PrefixWindow Z A x w d k Λ :=
  ⟨h.copy,h.width,h.gap,h.clear,h.pos,h.one,h.size,h.denom⟩

theorem PrefixWindow.lift (h : PrefixWindow Z A x w d k Λ) :
    ∃ z : ℕ → ℤ, ∀ n < x-w, (z n:ℚ) = d*coeff n Z := by
  classical
  exact ⟨fun n => if hn : n < x-w then Classical.choose (h.clear n hn) else 0,
    fun n hn => by dsimp only; rw [dite_eq_left hn]; exact Classical.choose_spec (h.clear n hn)⟩

theorem Packet.lift (h : Packet K Z A x w d k Λ) :
    ∃ z : ℕ → ℤ, ∀ n < x-w, (z n:ℚ) = d*coeff n Z :=
  h.window.lift

theorem prefixImage (φ : K →+* E) (α : K) (ne : α ≠ 0) (z : ℕ → ℤ)
    (clear : ∀ n < x-w, (z n:ℚ) = d*coeff n Z) :
    (φ α)^(x-w/2)*φ (commonPrefix α⁻¹ z x w) = (d:E)*headAt (φ α) Z x w := by
  have nz : φ α ≠ 0 := (map_ne_zero φ).mpr ne
  rw [commonPrefix,map_sum,mul_sum,headAt,mul_sum]
  apply sum_congr rfl
  intro n hn
  have len : n ≤ x-w/2 := by have := mem_range.mp hn; omega
  have eq := congrArg (fun q : ℚ => (q:E)) (clear n (mem_range.mp hn))
  simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast] at eq
  have power : (φ α)^(x-w/2) * ((φ α)⁻¹)^(x-w/2-n) = (φ α)^n := by
    rw [inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ nz),← pow_add,Nat.add_sub_of_le len]
  rw [map_mul,map_intCast,map_pow,map_inv₀,eq,termAt,mul_left_comm,power]
  ring

def tailCost (x w k : ℕ) (Λ r : ℝ) :=
  1+exp Λ*((1+(x:ℝ)+w)^k+(1+w:ℝ)^k)*tailFactor r k

theorem localPrefixWindow [CompleteSpace E] (φ : K →+* E) (α : K) (ne : α ≠ 0)
    (rp : 0 < ‖φ α‖) (lt : ‖φ α‖ < 1)
    (h : PrefixWindow Z A x w d k Λ) (z : ℕ → ℤ)
    (clear : ∀ n < x-w, (z n:ℚ) = d*coeff n Z)
    (coeffs : ∀ n, ‖((coeff n Z:ℚ):E)‖ + ‖((coeff n A:ℚ):E)‖ ≤ exp Λ*(1+n:ℝ)^k)
    (small : ‖valueAt (φ α) Z‖ ≤ ‖φ α‖^(x+w)) :
    ‖φ (commonPrefix α⁻¹ z x w)‖ ≤
      d*(tailCost x w k Λ ‖φ α‖ + tailCost x w k Λ ‖φ α‖)*‖φ α‖^(w/2) ∧
    (commonPrefix α⁻¹ z x w = 0 →
      ‖valueAt (φ α) A‖ ≤ tailCost x w k Λ ‖φ α‖*‖φ α‖^w) := by
  have hz : CoeffAt E Z (exp Λ) k := fun n =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (coeffs n)
  have ha : CoeffAt E A (exp Λ) k := fun n =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (coeffs n)
  have tail := localTail h.copy hz ha (exp_pos _).le rp lt small
  have image := prefixImage φ α ne z clear
  let r := ‖φ α‖
  let C := tailCost x w k Λ r
  have cp : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans tail) (pow_pos rp _)
  constructor
  · have head : ‖headAt (φ α) Z x w‖ ≤ (C+C)*r^x := by
      have low := norm_sub_le (headAt (φ α) Z x w + φ α ^ x * valueAt (φ α) A)
        (φ α ^ x * valueAt (φ α) A)
      rw [add_sub_cancel_right,norm_mul,norm_pow] at low
      have val : ‖valueAt (φ α) A‖ ≤ exp Λ*tailFactor r k := by
        simpa [valueAt,r] using (shiftBound ha (exp_pos _).le rp lt 0).2
      have fc : exp Λ*tailFactor r k ≤ C := by
        have nonneg : 0 ≤ tailFactor r k := tsum_nonneg fun _ => by positivity
        have ge : 1 ≤ (1+(x:ℝ)+w)^k + (1+w:ℝ)^k :=
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) w] : 1 ≤ (1:ℝ)+w)).trans
            (le_add_of_nonneg_left (by positivity))
        exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos Λ).le ge) nonneg).trans
          (le_add_of_nonneg_left zero_le_one)
      have cap : r^(x+w) ≤ r^x := pow_le_pow_of_le_one (by positivity) lt.le (by omega)
      have tmp := low.trans (add_le_add (tail.trans (mul_le_mul_of_nonneg_left cap cp))
        (mul_le_mul_of_nonneg_left (val.trans fc) (pow_nonneg rp.le x)))
      exact tmp.trans_eq (by unfold C tailCost r; ring)
    apply le_of_mul_le_mul_left _ (pow_pos rp (x-w/2))
    rw [← norm_pow,← norm_mul,image,norm_mul,norm_pow]
    have wd := h.gap
    have dn : ‖(d:E)‖ ≤ (d:ℝ) := by
      simpa using norm_sum_le (range d) (fun _ => (1:E))
    refine (mul_le_mul dn head (norm_nonneg _) (by positivity)).trans_eq ?_
    have split : r^(x-w/2)*r^(w/2) = r^x := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    change (d:ℝ)*((C+C)*r^x) = r^(x-w/2)*(d*(C+C)*r^(w/2))
    rw [← split]; ring
  · intro zero
    rw [zero,map_zero,mul_zero] at image
    have head := (mul_eq_zero.mp image.symm).resolve_left (Nat.cast_ne_zero.mpr h.pos.ne')
    rw [head,zero_add,norm_mul,norm_pow,pow_add] at tail
    exact le_of_mul_le_mul_left (tail.trans_eq (by unfold tailCost; ring)) (pow_pos rp x)
theorem localPrefix [CompleteSpace E] (φ : K →+* E) (α : K) (ne : α ≠ 0)
    (rp : 0 < ‖φ α‖) (lt : ‖φ α‖ < 1)
    (h : Packet K Z A x w d k Λ) (z : ℕ → ℤ)
    (clear : ∀ n < x-w, (z n:ℚ) = d*coeff n Z)
    (coeffs : ∀ n, ‖((coeff n Z:ℚ):E)‖ + ‖((coeff n A:ℚ):E)‖ ≤ exp Λ*(1+n:ℝ)^k)
    (small : ‖valueAt (φ α) Z‖ ≤ ‖φ α‖^(x+w)) :
    ‖φ (commonPrefix α⁻¹ z x w)‖ ≤
      d*(tailCost x w k Λ ‖φ α‖ + tailCost x w k Λ ‖φ α‖)*‖φ α‖^(w/2) ∧
    (commonPrefix α⁻¹ z x w = 0 →
      ‖valueAt (φ α) A‖ ≤ tailCost x w k Λ ‖φ α‖*‖φ α‖^w) :=
  localPrefixWindow φ α ne rp lt h.window z clear coeffs small

end
end I4Descenso
