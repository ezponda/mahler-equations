import ArticleOne.I4DescensoRotationClass
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Fintype.Pigeonhole

namespace I4Descenso.Rotation
open PowerSeries
noncomputable section

/-- The nonperiodic prefix is allowed even when p and e are not coprime. -/
theorem eventualPowerResidue (p e : ℕ) (ep : 0 < e) :
    ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, p^(n+period) ≡ p^n [MOD e] := by
  let f : ℕ → Fin e := fun n => ⟨p^n % e,Nat.mod_lt _ ep⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  suffices ordered : ∀ i j, i < j → f i = f j →
      ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, p^(n+period) ≡ p^n [MOD e] by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ordered i j lt eq
    · exact ordered j i lt eq.symm
  intro i j lt eq
  refine ⟨i,j-i,by omega,?_⟩
  intro n hn
  have congr : p^j ≡ p^i [MOD e] := congrArg Fin.val eq.symm
  have addRight := congr.mul_right (p^(n-i))
  rw [← pow_add,← pow_add] at addRight
  convert addRight using 2 <;> omega

variable {F : Type*} [Field F]

private theorem commuteNatZpow (u : Fˣ) (z : ℤ) (n : ℕ) :
    (u^z)^n = (u^n)^z := by
  rw [← zpow_natCast (u^z),← zpow_natCast u n,← zpow_mul,← zpow_mul,mul_comm]

/-- Closure under prime-power rotations implies closure under arbitrary finite-order rotations. -/
theorem stableOfPrimePower (W : Set (PowerSeries F))
    (primePower : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∀ a : F, a^(p^k) = 1 →
      ∀ f ∈ W, rescale a f ∈ W) :
    ∀ e : ℕ, 0 < e → ∀ a : F, a^e = 1 → ∀ f ∈ W, rescale a f ∈ W := by
  apply Nat.recOnPrimeCoprime
  · intro h
    omega
  · intro p k pp _ a root f mem
    exact primePower p pp k a root f mem
  intro b c bp cp cop recurB recurC _ a root f mem
  have nz : a ≠ 0 := by
    intro eq
    rw [eq,zero_pow (Nat.mul_pos (by omega) (by omega)).ne'] at root
    exact zero_ne_one root
  let u := Units.mk0 a nz
  have unitRoot : u^(b*c) = 1 := Units.ext root
  let v := (u^c)^(Nat.gcdB b c)
  let w := (u^b)^(Nat.gcdA b c)
  have vb : v^b = 1 := by
    unfold v
    rw [commuteNatZpow,← pow_mul,Nat.mul_comm,unitRoot,one_zpow]
  have wc : w^c = 1 := by
    unfold w
    rw [commuteNatZpow,← pow_mul,unitRoot,one_zpow]
  have decomp : v*w = u := by
    have bezout := Nat.gcd_eq_gcd_ab b c
    rw [cop,Int.natCast_one] at bezout
    unfold v w
    rw [← zpow_natCast u c,← zpow_natCast u b,← zpow_mul,← zpow_mul,← zpow_add,
      add_comm,← bezout,zpow_one]
  have vbF : (v:F)^b = 1 := by exact congrArg Units.val vb
  have wcF : (w:F)^c = 1 := by exact congrArg Units.val wc
  have aeq : (v:F)*(w:F) = a := congrArg Units.val decomp
  rw [← aeq,← rescale_rescale]
  exact recurC (by omega) w wcF _ (recurB (by omega) v vbF f mem)

end
end I4Descenso.Rotation
