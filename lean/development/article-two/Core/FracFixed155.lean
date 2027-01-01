import Core.Expand155
import Core.Inc155
noncomputable section
namespace II155
open PowerSeries
variable {C : Type} [Field C]
private theorem fixedOrder (q : ℕ) (hq : 2 ≤ q)
    (a b : PowerSeries C) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : expand q (by omega) a * b = a * expand q (by omega) b) :
    a.order.toNat = b.order.toNat := by
  have E := congrArg PowerSeries.order e
  have A := ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr ha)
  have B := ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hb)
  rw [order_mul,order_mul,order_expand,order_expand,← A,← B,nsmul_eq_mul,nsmul_eq_mul] at E
  have H : q * a.order.toNat + b.order.toNat = a.order.toNat + q * b.order.toNat := by
    exact_mod_cast E
  rcases lt_trichotomy a.order.toNat b.order.toNat with h|h|h
  · nlinarith
  · exact h
  · nlinarith

theorem fracFixed (q : ℕ) (hq : 2 ≤ q)
    (f : FractionRing (PowerSeries C) →+* FractionRing (PowerSeries C))
    (hf : ∀ y, f (algebraMap (PowerSeries C) _ y) =
      algebraMap (PowerSeries C) _ (expand q (by omega) y))
    (x : FractionRing (PowerSeries C)) (hx : f x = x) :
    ∃ c : C, x = algebraMap (PowerSeries C) _ (PowerSeries.C c) := by
  let e := algebraMap (PowerSeries C) (FractionRing (PowerSeries C))
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (PowerSeries C) x
  have bn := nonZeroDivisors.ne_zero hb
  have eb : e b ≠ 0 := (map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr bn
  let m := b.order.toNat
  let c := coeff m a / coeff m b
  let d := a - PowerSeries.C c * b
  have dz : coeff m d = 0 := by
    rw [show d = _ from rfl,map_sub,coeff_C_mul,div_mul_cancel₀ _ (coeff_order bn),sub_self]
  have cross : expand q (by omega) a * b = a * expand q (by omega) b := by
    rw [map_div₀] at hx
    have H := (div_eq_div_iff (show f (e b) ≠ 0 from (map_ne_zero f).mpr eb) eb).mp hx
    rw [hf,hf] at H
    exact IsFractionRing.injective (PowerSeries C) (FractionRing (PowerSeries C))
      (by rw [map_mul,map_mul]; exact H)
  have cd : expand q (by omega) d * b = d * expand q (by omega) b := by
    simp only [d,map_sub,map_mul,expand_C,sub_mul,cross]
    ring
  have z : d = 0 := by
    by_contra hn
    have hn' := coeff_order hn
    rw [fixedOrder q hq d b hn bn cd] at hn'
    exact hn' dz
  refine ⟨c,(div_eq_iff eb).mpr ?_⟩
  rw [← map_mul,sub_eq_zero.mp z]
end II155
