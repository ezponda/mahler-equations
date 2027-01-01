import Core.CycleLift175
import Core.Order175

/-!
The constant-chain pole argument in II, 5.6. A pole of the inhomogeneous
term at a torsion point must exist, and its poles must avoid orders
divisible by q. The input need not be regular on every q-periodic orbit.
No primality of q is used. This step starts after rationality of Z.
-/

namespace BetaII.MixedPoles
open II106 II174 II175

variable {C : Type} [Field C] {q l : ℕ}

private theorem weighted {P : Polynomial C} {f : RatFunc C}
    (hq : 0 < q) (qn : (q : C) ≠ 0) (fn : f ≠ 0) (pn : P ≠ 0)
    (x : Cˣ) (m : ℕ) :
    ord (rf P * (sig q f)^m) x =
      (P.rootMultiplicity (x : C) : ℚ) + (m : ℚ) * ord f (x^q) := by
  have n : sig q f ≠ 0 := by
    rw [sigEq hq]
    exact (map_ne_zero_iff _ (II174.sub C hq).injective).mpr fn
  have p : rf P ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr pn
  rw [ord_mul _ _ p (pow_ne_zero _ n), ordRF, ord_pow _ n, ordSig hq qn]

/-- No rational solution of the scalar equation with the given pole pattern. -/
theorem exclusion [IsAlgClosed C] {A B : Polynomial C} {G f : RatFunc C}
    (hq : 1 < q) (qn : (q : C) ≠ 0) (hl : 1 < l)
    (an : A ≠ 0) (bn : B ≠ 0)
    (top : ∀ y : Cˣ, q ∣ orderOf y → B.eval (y : C) ≠ 0)
    (input : ∃ x : Cˣ, 0 < orderOf x ∧ ord G x < 0)
    (free : ∀ y : Cˣ, q ∣ orderOf y → 0 ≤ ord G y)
    (eq : f - (rf A * sig q f + rf B * (sig q f)^l) = G) : False := by
  classical
  obtain ⟨x,xt,px⟩ := input
  have pos : 0 < q := by omega
  have fn : f ≠ 0 := by
    intro z
    rw [← eq, z, sigEq pos, map_zero, zero_pow (show l ≠ 0 by omega),
      mul_zero, mul_zero, zero_add, sub_zero, ordZero] at px
    exact (lt_irrefl _ px)
  have short (y : Cˣ) := weighted pos qn fn an y 1
  simp only [pow_one, Nat.cast_one, one_mul] at short
  have long (y : Cˣ) := weighted pos qn fn bn y l
  obtain ⟨u,ut,pu⟩ : ∃ u : Cˣ, 0 < orderOf u ∧ ord f u < 0 := by
    by_cases h : ord f x < 0
    · exact ⟨x,xt,h⟩
    refine ⟨x^q, Nat.pos_of_dvd_of_pos (orderOf_pow_dvd q) xt, ?_⟩
    by_contra! h'
    have r : 0 ≤ ord (rf A * sig q f + rf B * (sig q f)^l) x := by
      apply regAdd
      · rw [short]
        positivity
      · rw [long]
        positivity
    rw [← eq] at px
    exact (not_lt_of_ge (regSub (le_of_not_gt h) r)) px
  let s := (ord f).support.filter (fun y => ord f y < 0)
  have mem (y : Cˣ) : y ∈ s ↔ ord f y < 0 := by
    simp only [s, Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨And.right, fun h => ⟨h.ne,h⟩⟩
  have us := (mem u).mpr pu
  obtain ⟨z,zs,maximal⟩ := s.exists_max_image orderOf ⟨u,us⟩
  have zt := lt_of_lt_of_le ut (maximal u us)
  obtain ⟨y,e,py⟩ := primitiveLift (IsPrimitiveRoot.orderOf z) zt pos qn
  have yo := (IsPrimitiveRoot.orderOf y).unique py
  have dv : q ∣ orderOf y := by rw [yo]; exact dvd_mul_right _ _
  have small := (mem z).mp zs
  have lo := long y
  have sh := short y
  rw [e, Polynomial.rootMultiplicity_eq_zero
    (show ¬B.IsRoot (y:C) from top y dv), Nat.cast_zero, zero_add] at lo
  rw [e] at sh
  have drop : (l:ℚ) * ord f z < ord f z := by
    have h : (1:ℚ) < l := by exact_mod_cast hl
    nlinarith
  have neg := lo.trans_lt (drop.trans small)
  have low := lo.trans_lt (drop.trans_le (le_add_of_nonneg_left
    (Nat.cast_nonneg (A.rootMultiplicity (y:C))) |>.trans_eq sh.symm))
  have pole : ord (rf A * sig q f + rf B * (sig q f)^l) y < 0 := by
    rw [add_comm, domAdd neg low]
    exact neg
  have key := domAdd pole (pole.trans_le (free y dv))
  rw [add_comm, ← eq, sub_add_cancel] at key
  have hi := maximal y ((mem y).mpr (key.trans_lt pole))
  rw [yo] at hi
  exact (not_lt_of_ge hi) (by simpa using Nat.mul_lt_mul_of_pos_right hq zt)

end BetaII.MixedPoles
