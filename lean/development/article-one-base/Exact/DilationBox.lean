import Exact.UniformBands
import Exact.EdgeBand

/-! All dense periods and impulse degrees in a box divide a single integer.
The other primes of the numerator and all conductors are absorbed once. -/
noncomputable section
namespace ArticleI
open Finset
open scoped Classical
variable {T : Alphabet} {L : Labels} {I : Type} [Fintype I]

def levelOf : Option Label → ℕ
  | none => 1
  | some a => a.level

def weightOf : Option Label → ℕ
  | none => 0
  | some a => a.weight

namespace Axis
variable (s : Axis T)
def other (a : T →₀ ℕ) := ∏ j ∈ (univ.erase s.x).erase s.y, j.val ^ a j
def P := s.x.val ^ s.v
def Q := s.y.val ^ s.u
def B := s.P*s.Q

theorem factors (a : T →₀ ℕ) :
    index T a = s.x.val ^ a s.x * s.y.val ^ a s.y * s.other a := by
  unfold index other
  rw [← mul_prod_erase _ _ (mem_univ s.x),← mul_prod_erase (univ.erase s.x) _
    (mem_erase.mpr ⟨s.ne.symm,mem_univ s.y⟩),mul_assoc]

theorem sameOther {a b : T →₀ ℕ} (e : (s.tag a).2 = (s.tag b).2) :
    s.other a = s.other b := by
  apply prod_congr rfl
  intro j hj
  obtain ⟨h,h'⟩ := mem_erase.mp hj
  have eq := congrFun e ⟨j,(mem_erase.mp h').1,h⟩
  have u : a j = b j := Nat.cast_injective (R:=ℤ) eq
  rw [u]

theorem block (a : T →₀ ℕ) {n : ℕ} (x : s.v*n ≤ a s.x) (y : s.u*n ≤ a s.y) :
    s.B^n ∣ index T a := by
  rw [factors,B,mul_pow,P,Q,← pow_mul,← pow_mul]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (pow_dvd_pow _ x) (pow_dvd_pow _ y)) _
end Axis

namespace PrimitiveBands
variable {s : Axis T} {f : I → Series} (r : PrimitiveBands s L f)

def factor := ((∏ b ∈ r.pool, s.other b) * ∏ j : L, levelOf j.val) * s.y.val^r.cost
def box (n J : ℕ) := r.factor * (s.P^n * s.Q^(n-J))

include r in
omit [Fintype I] in
theorem px : 2 ≤ s.P := by
  exact (r.ht _ s.x.property).two_le.trans (Nat.le_self_pow s.pv.ne' _)
include r in
omit [Fintype I] in
theorem qy : 2 ≤ s.Q := by
  exact (r.ht _ s.y.property).two_le.trans (Nat.le_self_pow s.pu.ne' _)

theorem factorPos : 0 < r.factor := by
  apply Nat.mul_pos _ (pow_pos (r.ht _ s.y.property).pos _)
  apply Nat.mul_pos
  · exact prod_pos fun b _ => prod_pos fun j _ => pow_pos (r.ht _ j.property).pos _
  apply prod_pos
  intro j _
  cases j.val with
  | none => exact Nat.one_pos
  | some a => exact a.positive

theorem boxDiv {n J : ℕ} {a : T →₀ ℕ} (j : L) (c : I → K)
    (nz : MvPowerSeries.coeff a (r.frac j c) ≠ 0)
    (ax : a s.x < s.v*n) (ay : a s.y ≤ s.u*(n-J) + r.cost) :
    index T a * levelOf j.val ∣ r.box n J := by
  obtain ⟨_,b,hb,e⟩ := r.origin j c a nz
  have d := mul_dvd_mul (dvd_prod_of_mem (fun b => s.other b) hb)
    (dvd_prod_of_mem (fun j : L => levelOf j.val) (mem_univ j))
  rw [s.sameOther e] at d
  rw [s.factors,box,factor,Axis.P,Axis.Q,← pow_mul,← pow_mul]
  rw [show ∀ x y z w : ℕ, x*y*z*w = z*w*(x*y) by intros;ring]
  conv_rhs => rw [show ∀ x y z w : ℕ, x*y*(z*w) = x*(z*(w*y)) by intros;ring]
  apply mul_dvd_mul d
  rw [← pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ ax.le) (pow_dvd_pow _ ay)

theorem boxFull {n : ℕ} {a : T →₀ ℕ} (j : L) (c : I → K)
    (nz : MvPowerSeries.coeff a (r.frac j c) ≠ 0) (ax : a s.x < s.v*n) :
    index T a * levelOf j.val ∣ r.box n 0 := by
  apply r.boxDiv j c nz ax
  rw [Nat.sub_zero]
  have z := r.weightLimits j c a nz
  apply Nat.le_of_mul_le_mul_left _ s.pv
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm s.v s.u,Nat.mul_assoc]
  exact z.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ax.le) (Nat.le_mul_of_pos_left _ s.pv))

theorem near {n J : ℕ} {a : T →₀ ℕ} (j : L) (c : I → K)
    (nz : MvPowerSeries.coeff a (r.frac j c) ≠ 0) (hi : s.u*(n-J) < a s.y) :
    s.B^(n-(J+r.cost)) ∣ index T a := by
  apply s.block
  · have z := r.weightLimits j c a nz
    have e := Nat.mul_lt_mul_of_pos_left hi s.pv
    rw [← Nat.mul_assoc,Nat.mul_comm s.v s.u] at e
    apply Nat.le_of_mul_le_mul_left _ s.pu
    rw [← Nat.mul_assoc,← Nat.sub_sub,Nat.mul_sub]
    have k := Nat.le_mul_of_pos_left r.cost (Nat.mul_pos s.pu s.pv)
    omega
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.le_add_right J r.cost) n)).trans hi.le
end PrimitiveBands
end ArticleI
