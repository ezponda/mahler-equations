import Core.Defs175
namespace II175
open II106 II174 Polynomial
variable {C : Type} [Field C] {q : ℕ}

theorem ordRF (P : Polynomial C) (x : Cˣ) :
    ord (rf P) x = P.rootMultiplicity (x:C) := by
  simp [ord,rf,rootsQ_apply]
theorem ordZero (x : Cˣ) : ord (0:RatFunc C) x = 0 := by
  simpa [rf] using ordRF (0:Polynomial C) x
theorem ordNeg (f : RatFunc C) (x : Cˣ) : ord (-f) x = ord f x := by
  by_cases n : f = 0
  · simp [n]
  have z := ord_mul (-1:RatFunc C) (-1) (by simp) (by simp) x
  have E : ord (1:RatFunc C) x = 0 := by
    have H := ord_mul (1:RatFunc C) 1 one_ne_zero one_ne_zero x
    rw [one_mul] at H;linarith
  rw [neg_mul_neg,one_mul,E] at z
  have h := ord_mul (-1:RatFunc C) f (by simp) n x
  rw [neg_one_mul] at h
  linarith

theorem sigEq (hq : 0 < q) (f : RatFunc C) : sig q f = II174.sub C hq f := by
  conv_rhs => rw [← f.num_div_denom,map_div₀]
  change _ = II174.sub C hq (embed C f.num) / II174.sub C hq (embed C f.denom)
  rw [sub_emb,sub_emb,expand_eq_comp_X_pow,expand_eq_comp_X_pow];rfl

theorem ordSig (hq : 0 < q) (qn : (q:C) ≠ 0) (f : RatFunc C) (x : Cˣ) :
    ord (sig q f) x = ord f (x^q) := by
  rw [sigEq hq]
  by_cases n : f = 0
  · rw [n,map_zero,ordZero,ordZero]
  exact ord_sub hq qn f n x

variable {a b : RatFunc C} {x : Cˣ}
theorem sumLe (n : a+b ≠ 0) : min (ord a x) (ord b x) ≤ ord (a+b) x := by
  by_cases an : a = 0
  · simp [an]
  by_cases bn : b = 0
  · simp [bn]
  have h : a + b = embed C (a.num*b.denom+b.num*a.denom) / embed C (a.denom*b.denom) := by
    have d (z : RatFunc C) : embed C z.denom ≠ 0 := (map_ne_zero_iff _ embInj).mpr z.denom_ne_zero
    rw [map_add,map_mul,map_mul,map_mul,mul_comm (embed C b.num),← div_add_div _ _ (d a) (d b)]
    rw [show embed C a.num / embed C a.denom = a from a.num_div_denom,
      show embed C b.num / embed C b.denom = b from b.num_div_denom]
  have p : a.num*b.denom+b.num*a.denom ≠ 0 := by
    intro e;rw [h,e,map_zero,zero_div] at n;contradiction
  have d := mul_ne_zero a.denom_ne_zero b.denom_ne_zero
  have E := rootMultiplicity_add (x:C) p
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero an) b.denom_ne_zero),
    rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero bn) a.denom_ne_zero)] at E
  rw [h,ord_frac _ _ p d,rootMultiplicity_mul d]
  simp only [ord,Finsupp.sub_apply,rootsQ_apply,Nat.cast_add]
  rcases min_le_iff.mp E with e|e
  · apply min_le_iff.mpr;left
    have := Nat.cast_le (α:=ℚ) |>.mpr e
    push_cast at this;linarith
  · apply min_le_iff.mpr;right
    have := Nat.cast_le (α:=ℚ) |>.mpr e
    push_cast at this;linarith

theorem regAdd (ha : 0 ≤ ord a x) (hb : 0 ≤ ord b x) : 0 ≤ ord (a+b) x := by
  by_cases n : a+b = 0
  · rw [n,ordZero]
  exact (le_min ha hb).trans (sumLe n)
theorem regSub (ha : 0 ≤ ord a x) (hb : 0 ≤ ord b x) : 0 ≤ ord (a-b) x := by
  rw [sub_eq_add_neg]; exact regAdd ha (by rwa [ordNeg])
theorem domAdd (ha : ord a x < 0) (h : ord a x < ord b x) : ord (a+b) x = ord a x := by
  have n : a+b ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,ordNeg] at h
    exact h.false
  have an : a+b + -b ≠ 0 := by
    rw [add_neg_cancel_right]
    intro e;rw [e,ordZero] at ha;exact ha.false
  have E := sumLe (x:=x) an
  rw [ordNeg,add_neg_cancel_right] at E
  exact le_antisymm ((min_le_iff.mp E).resolve_right h.not_ge)
    ((min_eq_left h.le).symm.le.trans (sumLe n))
theorem domSub (ha : ord a x < 0) (h : ord a x < ord b x) : ord (a-b) x = ord a x := by
  rw [sub_eq_add_neg];exact domAdd ha (by rwa [ordNeg])
end II175
