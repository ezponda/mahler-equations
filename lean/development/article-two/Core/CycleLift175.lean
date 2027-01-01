import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Core.Defs175
namespace II175
open II106
variable {C : Type} [Field C] {q l m : ℕ} {x : Cˣ}

theorem primitiveLift [IsAlgClosed C] {T : ℕ} (prim : IsPrimitiveRoot x T)
    (hT : 0 < T) (hm : 0 < m) (nz : (m:C)≠0) : ∃ y : Cˣ, y^m = x ∧ IsPrimitiveRoot y (m*T) := by
  let : NeZero T := ⟨hT.ne'⟩
  let : NeZero (m*T) := ⟨(Nat.mul_pos hm hT).ne'⟩
  let : NeZero (T:C) := (IsPrimitiveRoot.coe_units_iff.mpr prim).neZero'
  let : NeZero ((m*T:ℕ):C) := ⟨by rw [Nat.cast_mul]; exact mul_ne_zero nz (NeZero.ne _)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C (m*T)
  let u := Units.mk0 z (hz.ne_zero (Nat.mul_pos hm hT).ne')
  have pu : IsPrimitiveRoot u (m*T) := IsPrimitiveRoot.coe_units_iff.mp hz
  have pm := pu.pow_of_dvd hm.ne' (dvd_mul_right m T)
  rw [Nat.mul_div_cancel_left _ hm] at pm
  obtain ⟨a,_,ha⟩ := pm.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity T x).mpr prim.pow_eq_one)
  have ca := (pm.pow_iff_coprime hT a).mp (by rw [ha]; exact prim)
  obtain ⟨b,hb⟩ := ZMod.unitsMap_surjective (dvd_mul_left T m) (ZMod.unitOfCoprime a ca)
  let i := (b:ZMod (m*T)).val
  have he : i ≡ a [MOD T] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold i
    rw [← ZMod.cast_eq_val,← ZMod.unitsMap_val (dvd_mul_left T m),hb,ZMod.coe_unitOfCoprime]
  exact ⟨u^i,by rw [← pow_mul,mul_comm i m,pow_mul,pow_eq_pow_of_modEq he pm.pow_eq_one,ha],
    pu.pow_of_coprime _ (ZMod.val_coe_unit_coprime b)⟩

theorem cycleOrder (hq : 2 ≤ q) (hx : Periodic q x) :
    0 < orderOf x ∧ q.Coprime (orderOf x) := by
  obtain ⟨k,hk,h⟩ := hx
  have hp : 1 < q^k := one_lt_pow₀ hq hk.ne'
  have d : orderOf x ∣ q^k-1 := orderOf_dvd_of_pow_eq_one (by
    apply mul_right_cancel (b := x)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.le,h])
  exact ⟨Nat.pos_of_dvd_of_pos d (by omega), Nat.Coprime.of_dvd_right d
    (Nat.Coprime.of_dvd_left (dvd_pow_self q hk.ne')
      ((Nat.coprime_self_sub_right hp.le).mpr (Nat.coprime_one_right _)))⟩

theorem periodicLift [IsAlgClosed C] [Fact l.Prime] [CharP C l] (hq : 2 ≤ q)
    (hx : Periodic q x) (hm : valid l q m) :
    ∃ y : Cˣ, Periodic q y ∧ y^m = x ∧ orderOf y = m*orderOf x := by
  obtain ⟨ht,hc⟩ := cycleOrder hq hx
  have nz : (m:C) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff C l]
    exact (Fact.out : l.Prime).coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (dvd_mul_left l q) hm.2).symm
  obtain ⟨y,e,p⟩ := primitiveLift (IsPrimitiveRoot.orderOf x) ht hm.1 nz
  have c : q.Coprime (m*orderOf x) := (Nat.Coprime.of_dvd_right (dvd_mul_right q l) hm.2).symm.mul_right hc
  refine ⟨y, ⟨_,Nat.totient_pos.mpr (Nat.mul_pos hm.1 ht), ?_⟩, e, (IsPrimitiveRoot.orderOf y).unique p⟩
  exact (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient c) p.pow_eq_one).trans (pow_one _)
end II175
