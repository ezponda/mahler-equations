import Std
/-! Tests of the denominator clause alone. Arguments are evaluation functions.
Cross multiplication is a necessary identity for every polynomial presentation. -/
namespace Article.Poles
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K]

def Unity (w : K) := ∃ m : Nat, 0 < m ∧ w ^ m = 1

def Old (N D : K → K) := ∀ w, D w = 0 → N w ≠ 0 → Unity w

def AllowedDenominator (D : K → K) := D 0 ≠ 0 ∧ ∀ w, D w = 0 → Unity w

def Represents (N D A B : K → K) := ∀ w, N w * B w = A w * D w

theorem masking (A B : K → K) :
    Old (fun z => A z * B z) (fun z => B z * B z) ∧
    Represents (fun z => A z * B z) (fun z => B z * B z) A B := by
  constructor
  · intro w hw hn
    have : B w = 0 := by grind
    grind
  · intro w
    grind

theorem excludesAll {A B : K → K} {w : K}
    (ha : A w ≠ 0) (hb : B w = 0) (hw : ¬ Unity w) :
    ¬ ∃ N D, Represents N D A B ∧ AllowedDenominator D := by
  rintro ⟨N,D,h,_,good⟩
  have e := h w
  exact hw (good w (by grind))

variable [IsCharP K 0]

theorem halfNotUnity {w : K} (h : 2 * w = 1) : ¬ Unity w := by
  rintro ⟨m,hm,he⟩
  have inv (n : Nat) : (OfNat.ofNat (2^n) : K) * w^n = 1 := by
    induction n with
    | zero => rw [Nat.pow_zero, Semiring.pow_zero]; grind
    | succ n ih =>
      rw [Nat.pow_succ,Semiring.pow_succ,Semiring.ofNat_eq_natCast,Semiring.natCast_mul,← Semiring.ofNat_eq_natCast,← Semiring.ofNat_eq_natCast]
      have h2 : (OfNat.ofNat 2 : K) = 2 := by grind
      rw [h2]
      calc
        _ = ((OfNat.ofNat (2^n) : K) * w^n) * (2*w) := by grind
        _ = 1 := by rw [ih,h]; grind
  have eq := inv m
  rw [he,Semiring.mul_one] at eq
  have h0 := (IsCharP.ofNat_ext_iff (α := K) (p := 0) (x := 2^m) (y := 1)).mp eq
  have := Nat.one_lt_pow (a := 2) (n := m) (by omega) (by decide)
  omega

theorem forbidden (K : Type) [Field K] [IsCharP K 0] :
    ¬ ∃ N D : K → K, Represents N D id (fun z => 1 - 2*z) ∧ AllowedDenominator D := by
  have h : (2 : K) * (1/2) = 1 := by grind
  apply excludesAll (w := (1/2 : K)) _ _ (halfNotUnity h)
  · simp only [id]; grind
  · grind

theorem repeatedCyclotomic (K : Type) [Field K] [IsCharP K 0] :
    AllowedDenominator (fun z : K => (1-z)*(1-z)) := by
  constructor
  · grind
  · intro w h
    exact ⟨1,by decide,by rw [Semiring.pow_one]; grind⟩
end Article.Poles
