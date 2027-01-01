import Core.Ghost118
import Mathlib.NumberTheory.Padics.RingHoms
noncomputable section
namespace II119
open II118
variable (p : ℕ) [hp : Fact p.Prime] {K L : Type} [Field K] [CharZero K] [Field L]
    [Algebra ℚ_[p] L] (j : K →+* L)
def inc (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L] : ℤ_[p] →+* L :=
  (algebraMap ℚ_[p] L).comp PadicInt.Coe.ringHom
def base : Subring K := (inc p L).range.comap j
theorem inj : Function.Injective (inc p L) := by
  intro a b e
  exact Subtype.ext ((algebraMap ℚ_[p] L).injective e)
def rep (x : base p j) : ℤ_[p] := Classical.choose
  (show ∃ a : ℤ_[p], inc p L a = j x.val from x.property)
theorem rep_eq (x : base p j) : inc p L (rep p j x) = j x.val := Classical.choose_spec
  (show ∃ a : ℤ_[p], inc p L a = j x.val from x.property)
def toLocal : base p j →+* ℤ_[p] where
  toFun := rep p j
  map_zero' := by apply inj p (L:=L); rw [rep_eq];simp
  map_one' := by apply inj p (L:=L); rw [rep_eq];simp
  map_add' x y := by apply inj p (L:=L);rw [rep_eq,map_add,rep_eq,rep_eq];simp
  map_mul' x y := by apply inj p (L:=L);rw [rep_eq,map_mul,rep_eq,rep_eq];simp
def residue := PadicInt.toZMod.comp (toLocal p j)
theorem onto : Function.Surjective (residue p j) := by
  intro x
  exact ⟨x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
theorem ker (x : base p j) : residue p j x = 0 ↔ (p:base p j) ∣ x := by
  constructor
  · intro h
    change PadicInt.toZMod (rep p j x) = 0 at h
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
    obtain ⟨y,e⟩ := h
    have l := rep_eq p j x
    rw [e,map_mul,map_natCast] at l
    have z : (p:L) ≠ 0 := by
      rw [← map_natCast j]
      exact (map_ne_zero j).mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have mem : x.val / p ∈ base p j := by
      refine ⟨y,?_⟩
      rw [map_div₀,map_natCast,← l,mul_div_cancel_left₀ _ z]
    refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
    change x.val = (p:K)*(x.val/p)
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul]
attribute [local instance] II118.psZero
theorem actualGhost (F : PowerSeries (base p j)) (n : ℕ) :
    WittVector.ghostComponent n (II118.lift p (expandRing _ p hp.out.ne_zero)
      (seriesLift p (residue p j) (fun x => (ker p j x).mp) ZMod.pow_card) F) =
      PowerSeries.expand (p^n) (pow_ne_zero _ hp.out.ne_zero) F :=
  seriesGhost p (residue p j) (fun x => (ker p j x).mp) ZMod.pow_card F n
