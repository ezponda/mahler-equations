import Core.Defs175
import Core.Window174
noncomputable section
namespace II175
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

theorem towerImpossible [IsAlgClosed K] (hq : 2 ≤ q) (qn : (q:K) ≠ 0) (x : Kˣ)
    (hx : Periodic q x) (f : RatFunc K) (start : Pole f x ∨ Pole f (x^q))
    (step : ∀ y, Tower q x y → Pole f (y^q) → Pole f y) : False := by
  classical
  let S := {y : Kˣ | Pole f y ∧ ∃ n : ℕ, y^(q^n) = x}
  have fin : S.Finite := (ord f).support.finite_toSet.subset fun y hy =>
    Finsupp.mem_support_iff.mpr (ne_of_lt hy.1)
  let : Finite S := fin
  have ex (y : S) : ∃ z : S, z.val^q = y.val ∧ ¬ Periodic q z.val := by
    obtain ⟨z,e,h⟩ := nonper hq qn y.val
    obtain ⟨n,hn⟩ := y.property.2
    have H : ∃ n : ℕ, z^(q^n) = x := ⟨n+1,by rw [pow_succ',pow_mul,e,hn]⟩
    exact ⟨⟨z,step z ⟨h,H⟩ (e.symm ▸ y.property.1),H⟩,e,h⟩
  choose g eg ng using ex
  have inj : Function.Injective g := fun a b e =>
    Subtype.ext ((eg a).symm.trans (by rw [e,eg]))
  have bad (z : S) : ¬ Periodic q z.val := by
    obtain ⟨y,rfl⟩ := Finite.surjective_of_injective inj z
    exact ng y
  rcases start with h|h
  · exact bad ⟨x,h,0,by simp⟩ hx
  obtain ⟨n,hn,e⟩ := hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact bad ⟨x^q,h,k,by rw [← pow_mul,← pow_succ',e]⟩
    ⟨k+1,hn,by change (x^q)^(q^(k+1)) = x^q; rw [← pow_mul,Nat.mul_comm,pow_mul,e]⟩
end II175
