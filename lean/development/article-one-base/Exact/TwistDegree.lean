import Exact.Twist

/-! Initial forms commute with rotation and rational translation.
This coefficient proof does not divide by the leading coefficient. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {I : Type} {p d : ℕ} {P Q : GermPoly I} {m : I →₀ ℕ}

def limited (d : ℕ) (P : GermPoly I) := ∀ a : I →₀ ℕ, d < a.degree → P.coeff a = 0

theorem limitedDeriv (h : limited (d+1) P) (i : I) : limited d (pderiv i P) := by
  intro m e
  rw [coeff_pderiv,h _ (by rw [map_add,Finsupp.degree_single];omega),zero_mul]

theorem splitExponent (h : m ≠ 0) : ∃ (i : I) (a : I →₀ ℕ), m = a + Finsupp.single i 1 := by
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp h
  exact ⟨i,m-Finsupp.single i 1,(Finsupp.sub_add_single_one_cancel hi).symm⟩

theorem limitedConstant (h : limited 0 P) : P = C (P.coeff 0) := by
  ext m
  by_cases e : m = 0
  · simp [e]
  obtain ⟨i,a,rfl⟩ := splitExponent e
  rw [coeff_C,if_neg (Ne.symm e),h _ (by rw [map_add,Finsupp.degree_single];omega)]

theorem positiveDerivativeFactor (a : I →₀ ℕ) (i : I) : (a i : Series) + 1 ≠ 0 := by
  intro e
  have t := congrArg PowerSeries.constantCoeff e
  rw [map_add,map_natCast,map_one,map_zero,← Nat.cast_succ] at t
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) t

theorem twistTop (g : Rot p) (y : I → Series) (h : limited d P)
    (m : I →₀ ℕ) (hm : d ≤ m.degree) :
    mvCoeff m (twist g y P) = rotate g (mvCoeff m P) := by
  induction d generalizing P m with
  | zero =>
    conv => lhs;rw [limitedConstant h,twistC]
    by_cases e : m = 0
    · simp [e]
    obtain ⟨i,a,rfl⟩ := splitExponent e
    rw [coeff_C,if_neg (Ne.symm e),h _ (by rw [map_add,Finsupp.degree_single];omega),map_zero]
  | succ d ih =>
    have ne : m ≠ 0 := by intro e; simp [e] at hm
    obtain ⟨i,a,rfl⟩ := splitExponent ne
    rw [map_add,Finsupp.degree_single] at hm
    have e := ih (limitedDeriv h i) a (by omega)
    rw [← twistDeriv,coeff_pderiv,coeff_pderiv] at e
    apply mul_right_cancel₀ (positiveDerivativeFactor a i)
    change _ = PowerSeries.rescale (rootVal p g) _ * _
    change _ = PowerSeries.rescale (rootVal p g) (_ * _) at e
    simpa only [map_mul,map_add,map_natCast,map_one] using e

def topSet (d : ℕ) (P : GermPoly I) := P.support.filter (fun m => m.degree = d)

theorem limitedOfEmpty (h : limited (d+1) P) (e : topSet (d+1) P = ∅) : limited d P := by
  intro m t
  by_cases v : m.degree = d+1
  · by_contra n
    have hm : m ∈ topSet (d+1) P := mem_filter.mpr ⟨mem_support_iff.mpr n,v⟩
    simp [e] at hm
  exact h m (by omega)

def crossTwist (g : Rot p) (y : I → Series) (P : GermPoly I) (m : I →₀ ℕ) :=
  C (mvCoeff m P) * twist g y P - C (rotate g (mvCoeff m P)) * P

theorem crossCoeff (g : Rot p) (y : I → Series) (h : limited d P) (a : I →₀ ℕ)
    (t : d ≤ a.degree) : mvCoeff a (crossTwist g y P m) =
      mvCoeff m P * rotate g (mvCoeff a P) - rotate g (mvCoeff m P) * mvCoeff a P := by
  rw [crossTwist,coeff_sub,coeff_C_mul,coeff_C_mul,twistTop g y h a t]

theorem crossLimited (g : Rot p) (y : I → Series) (h : limited d P) :
    limited d (crossTwist g y P m) := by
  intro a t
  rw [crossCoeff g y h a t.le,h a t,map_zero,mul_zero,mul_zero,sub_zero]

theorem crossSmaller (g : Rot p) (y : I → Series) (h : limited d P) (e : m ∈ topSet d P) :
    (topSet d (crossTwist g y P m)).card < (topSet d P).card := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨nz,t⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_support_iff.mpr ?_,t⟩
    intro z
    apply mem_support_iff.mp nz
    rw [crossCoeff g y h a t.ge,z,map_zero,mul_zero,mul_zero,sub_zero]
  · intro sub
    apply mem_support_iff.mp (mem_filter.mp (sub e)).1
    rw [crossCoeff g y h _ (mem_filter.mp e).2.ge,mul_comm,sub_self]
end ArticleI
