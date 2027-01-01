import Core.Return175
import Core.Window174
noncomputable section
namespace II216
open II175
open II106 II174 Polynomial
variable {K : Type} [Field K] {q l : ℕ}

private theorem repeatPeriod (x : Kˣ) (m : ℕ) (e : x^(q^m) = x) (n : ℕ) :
    x^(q^(m*n)) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,e]

private theorem perUnique {x y : Kˣ} (hx : Periodic q x) (hy : Periodic q y)
    (e : x^q = y^q) : x = y := by
  obtain ⟨m,hm,ex⟩ := hx
  obtain ⟨n,hn,ey⟩ := hy
  have E := repeatPeriod x m ex n
  have H := repeatPeriod y n ey m
  rw [Nat.mul_comm n m] at H
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm hn).ne'
  rw [hk,pow_succ',pow_mul,e] at E
  rw [hk,pow_succ',pow_mul] at H
  exact E.symm.trans H

private theorem nonper [IsAlgClosed K] (hq : 2 ≤ q) (qn : (q:K) ≠ 0) (x : Kˣ) :
    ∃ y : Kˣ, y^q = x ∧ ¬ Periodic q y := by
  obtain ⟨z,hz⟩ := II174.Orbit.root qn
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (show 0 < q by omega)
  let y := Units.mk0 b (by intro h; rw [h,zero_pow (by omega : q ≠ 0)] at hb; exact x.ne_zero hb.symm)
  let a := Units.mk0 z (hz.ne_zero (by omega))
  have ay : a ≠ 1 := fun e => hz.ne_one hq (congrArg Units.val e)
  have aq : a^q = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one)
  have yq : y^q = x := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hb)
  by_cases h : Periodic q y
  · have eq : (a*y)^q = y^q := by rw [mul_pow,aq,one_mul]
    exact ⟨a*y,eq.trans yq,fun h' => ay (mul_right_cancel ((perUnique h' h eq).trans (one_mul y).symm))⟩
  exact ⟨y,yq,h⟩

variable [IsAlgClosed K]
theorem rigid (hq : 2 ≤ q) (qn : (q:K) ≠ 0) {f : Kˣ → ℚ}
    (supp : ∀ y, f y ≠ 0 → Periodic q y) (e : cob q f) (x : Kˣ) : f x = 0 := by
  classical
  obtain ⟨u,hu⟩ := e
  have vanish (y : Kˣ) (hy : Periodic q y) : u y = 0 := by
    let S := ↥u.support
    have ex (z : S) : ∃ w : S, w.val^q = z.val ∧ ¬ Periodic q w.val := by
      obtain ⟨w,ew,hw⟩ := nonper hq qn z.val
      have h := hu w
      rw [ew,show f w = 0 by by_contra hn; exact hw (supp w hn)] at h
      exact ⟨⟨w,Finsupp.mem_support_iff.mpr (by rw [← sub_eq_zero.mp h.symm]; exact Finsupp.mem_support_iff.mp z.property)⟩,ew,hw⟩
    choose g eg ng using ex
    have inj : Function.Injective g := fun a b eq => Subtype.ext ((eg a).symm.trans (by rw [eq,eg]))
    by_contra h
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj (⟨y,Finsupp.mem_support_iff.mpr h⟩ : S)
    exact ng z (by rw [hz]; exact hy)
  by_contra hn
  have px := supp x hn
  have py : Periodic q (x^q) := by
    obtain ⟨n,h,e⟩ := px
    exact ⟨n,h,by rw [← pow_mul,Nat.mul_comm,pow_mul,e]⟩
  exact hn (by rw [hu,vanish x px,vanish _ py,sub_self])

theorem reflect {m : ℕ} {x : Kˣ} (hq : 2 ≤ q) (hm : Nat.Coprime q m)
    (hx : Periodic q (x^m)) : Periodic q x := by
  obtain ⟨h,c⟩ := cycleOrder hq hx
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hm; omega)
  have cp := hm.mul_right c
  have po : x^(m*orderOf (x^m)) = 1 := by rw [pow_mul,pow_orderOf_eq_one]
  exact ⟨_,Nat.totient_pos.mpr (Nat.mul_pos mp h),
    (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient cp) po).trans (pow_one _)⟩
end II216
