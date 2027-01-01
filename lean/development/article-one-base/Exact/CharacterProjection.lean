import Exact.Interpolation
import Exact.Characters

/-! Primitive projections on all units of a common level. The character is
evaluated on the translated argument even when it is a nonunit. -/
noncomputable section
namespace ArticleI
open DirichletCharacter Finset
open scoped Classical
variable {M d : ℕ} [NeZero M]

def dualWeight (χ : DirichletCharacter K M) (i : (ZMod M)ˣ) : ℂ :=
  (embed (χ i))⁻¹

theorem characterFibre (χ : DirichletCharacter K M) (hd : d ∣ M)
    (lt : d < χ.conductor) (a : (ZMod d)ˣ) :
    ∑ i : (ZMod M)ˣ with ZMod.unitsMap hd i = a, dualWeight χ i = 0 := by
  have n : ¬ (ZMod.unitsMap hd).ker ≤ χ.toUnitHom.ker := by
    intro h
    exact lt.not_ge (Nat.sInf_le ((mem_conductorSet_iff χ).mpr
      ((factorsThrough_iff_ker_unitsMap hd).mpr h)))
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp n
  change ZMod.unitsMap hd x = 1 at hx
  have ne : dualWeight χ x ≠ 1 := by
    unfold dualWeight
    rw [Ne,inv_eq_one]
    intro e
    apply nx
    apply MonoidHom.mem_ker.mpr
    rw [Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one]
    exact embed.injective (by rw [map_one];exact e)
  rw [sum_filter]
  let f := fun i : (ZMod M)ˣ => if ZMod.unitsMap hd i = a then dualWeight χ i else 0
  have id : dualWeight χ x * (∑ i, f i) = ∑ i, f i := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft x) f]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [f,dualWeight,map_mul,hx,mul_ite,mul_comm]
  exact (mul_eq_zero.mp (show (dualWeight χ x-1) * (∑ i, f i) = 0 by rw [sub_mul,id,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ne)

theorem characterDrop (a r : Label) (hr : r.level ∣ M) (ha : a.level ∣ M)
    {p b : ℕ} (fp : p ∣ a.level) (pb : p ∣ b) (drop : a.level/p < r.level)
    (c : ℤ) (P : Polynomial ℂ) (k : ℕ) :
    ∑ i : (ZMod M)ˣ, dualWeight (changeLevel hr r.χ) i *
      (Polynomial.C (embed (a.χ ((b : ZMod a.level)*↑(i.val.val) - (c : ZMod a.level))))*P).coeff k = 0 := by
  let hd := (Nat.div_dvd_of_dvd fp).trans ha
  have : NeZero (a.level/p) := ⟨fun e => NeZero.ne M (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
  have eq (i j : (ZMod M)ˣ) (e : ZMod.unitsMap hd i = ZMod.unitsMap hd j) :
      (i.val.val : ℤ) ≡ j.val.val [ZMOD (↑(a.level/p) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_val,ZMod.natCast_val,← ZMod.unitsMap_val hd,← ZMod.unitsMap_val hd,e]
  have pr := characterFibre (changeLevel hr r.χ) hd (by
    rw [conductor_changeLevel,(isPrimitive_def _).mp r.primitive];exact drop)
  simpa using projectedShift fp pb (fun i : (ZMod M)ˣ => (i.val.val : ℤ))
    (ZMod.unitsMap hd) eq (dualWeight (changeLevel hr r.χ)) (by intro i; convert! pr i using 2; congr) c (fun t => embed (a.χ (t : ZMod a.level)))
    (fun u v h => by rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr h]) P k

theorem dualCharacter (χ ψ : DirichletCharacter K M) :
    ∑ i : (ZMod M)ˣ, dualWeight χ i * embed (ψ i) =
      if χ = ψ then (Fintype.card (ZMod M)ˣ : ℂ) else 0 := by
  let θ := χ⁻¹ * ψ
  have act (i : (ZMod M)ˣ) : dualWeight χ i * embed (ψ i) = embed (θ i) := by
    simp [θ,dualWeight,MulChar.inv_apply]
  simp_rw [act,← map_sum]
  split
  next e =>
    have t : θ = 1 := by unfold θ;rw [e,inv_mul_cancel]
    simp [t]
  next e =>
    have n : θ ≠ 1 := by unfold θ;rw [Ne,inv_mul_eq_one];exact e
    obtain ⟨x,hx⟩ := MulChar.ne_one_iff.mp n
    rw [← map_zero embed]
    apply congrArg embed
    refine eq_zero_of_mul_eq_self_left hx ?_
    simpa only [mul_sum,← map_mul,Units.val_mul,Equiv.coe_mulLeft] using
      Equiv.sum_comp (Equiv.mulLeft x) (fun i => θ i.val)
end ArticleI
