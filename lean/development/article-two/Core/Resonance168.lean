import Core.Relation168
noncomputable section
namespace II168
open II155 PowerSeries
variable {C : Type} [Field C] {q l : ℕ} [hp : Fact l.Prime] [CharP C l]

omit [CharP C l] hp in
private theorem ord (hq : 2 ≤ q) (hl : 0 < l)
    (a b : PowerSeries C) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : (expand q (by omega) a)^l * b = a * (expand q (by omega) b)^l) :
    a.order.toNat = b.order.toNat := by
  have E := congrArg PowerSeries.order e
  have A := ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr ha)
  have B := ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hb)
  rw [order_mul,order_mul,order_pow,order_pow,order_expand,order_expand,← A,← B] at E
  simp only [nsmul_eq_mul,← mul_assoc] at E
  have H : l*q*a.order.toNat + b.order.toNat = a.order.toNat + l*q*b.order.toNat := by
    exact_mod_cast E
  have h : 2 ≤ l*q := hq.trans (Nat.le_mul_of_pos_left _ hl)
  rcases lt_trichotomy a.order.toNat b.order.toNat with h'|h'|h'
  · nlinarith
  · exact h'
  · nlinarith

private theorem const (hq : 2 ≤ q) (a b : PowerSeries C) (hb : b ≠ 0)
    (e : (expand q (by omega) a)^l * b = a * (expand q (by omega) b)^l) :
    ∃ c : C, a = PowerSeries.C c * b := by
  let lead (f : PowerSeries C) := constantCoeff f.divXPowOrder
  have lc (f : PowerSeries C) : lead (expand q (by omega) f) = lead f := by
    simp [lead,constantCoeff_divXPowOrder,order_expand]
  have eq := congrArg lead e
  simp only [lead,divXPowOrder_mul,divXPowOrder_pow,map_mul,map_pow] at eq
  unfold lead at lc
  rw [lc,lc] at eq
  let c := lead a / lead b
  have bc : lead b ≠ 0 := mt constantCoeff_divXPowOrder_eq_zero_iff.mp hb
  have cp : c^l = c := by rw [show c = lead a / lead b from rfl,div_pow];exact (div_eq_div_iff (pow_ne_zero _ bc) bc).mpr eq
  let d := a - PowerSeries.C c * b
  have cd : expand q (by omega) d ^ l * b = d * (expand q (by omega) b)^l := by
    have : CharP (PowerSeries C) l := charP_of_injective_ringHom PowerSeries.C_injective l
    unfold d
    rw [map_sub,map_mul,expand_C,sub_pow_char,mul_pow,← map_pow PowerSeries.C,cp,sub_mul,e,sub_mul]
    ring
  have z : d = 0 := by
    by_contra hn
    have ne := coeff_order hn
    rw [ord hq hp.out.pos d b hn hb cd] at ne
    have ab : lead a = coeff b.order.toNat a := by
      by_cases ha : a = 0
      · simp [lead,ha]
      rw [show lead a = _ from constantCoeff_divXPowOrder,ord hq hp.out.pos a b ha hb e]
    apply ne
    rw [show d = _ from rfl,map_sub,coeff_C_mul,← ab,← show lead b = _ from constantCoeff_divXPowOrder]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ bc).symm
  exact ⟨c,sub_eq_zero.mp z⟩

theorem resonance [IsAlgClosed C] [CharP (O C) l] (w : Setup C q)
    (v : O C) (h : v = (w.σ v)^l) : w.σ v = v := by
  have : CharP (E C) l := charP_of_injective_ringHom (inc C).injective l
  have : CharP (R C) l := (algebraMap (R C) (E C)).charP (algebraMap (R C) (E C)).injective l
  let f := (frobenius (R C) l).comp w.a.f
  let g := (frobenius (E C) l).comp w.a.τ.toRingHom
  have comm (z : R C) : g (algebraMap (R C) (E C) z) = algebraMap (R C) (E C) (f z) := by
    change (w.a.τ _)^l = _
    rw [w.a.ext]
    exact (map_pow _ _ _).symm
  have fix (x : R C) (hx : f x = x) : ∃ c : C, x = algebraMap (PowerSeries C) _ (PowerSeries.C c) := by
    let e := algebraMap (PowerSeries C) (R C)
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (PowerSeries C) x
    have bn := nonZeroDivisors.ne_zero hb
    have eb : e b ≠ 0 := (map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr bn
    rw [map_div₀] at hx
    have H := (div_eq_div_iff (show f (e b) ≠ 0 from (map_ne_zero f).mpr eb) eb).mp hx
    have hf (a) : f (e a) = e ((expand q (by have := w.a.pos; omega) a)^l) := by
      change (w.a.f _)^l = _
      rw [w.a.acts,map_pow]
    rw [hf,hf,← map_mul,← map_mul] at H
    obtain ⟨c,hc⟩ := const w.a.pos a b bn (IsFractionRing.injective (PowerSeries C) (R C) H)
    exact ⟨c,(div_eq_iff eb).mpr (by rw [hc,map_mul])⟩
  have H : g (inc C v) = inc C v := by
    change (w.a.τ _)^l = _
    rw [← w.comm,← map_pow,← h]
  obtain ⟨c,hc⟩ := polyFixed ((algebraMap (PowerSeries C) (R C)).comp PowerSeries.C) f g comm fix _ H
  have eq : v = con C c := (inc C).injective (hc.trans (inc_C C c).symm)
  rw [eq]
  exact w.world.fix c

end II168
