import Exact.Bands

/-! A rational label for a failed angle. Bounds use whole powers of M.
Two corners of the same label may come from different failures. -/
noncomputable section
namespace ArticleI

def FractionAt (a b : ℤ) (c : ℚ) := b ≠ 0 ∧ (a:ℚ) / b = c

theorem sameFraction {a b d e : ℤ} {c f : ℚ}
    (h : FractionAt a b c) (k : FractionAt d e f) :
    c = f ↔ a*e = d*b := by
  rw [← h.2,← k.2,div_eq_div_iff (by exact_mod_cast h.1) (by exact_mod_cast k.1)]
  norm_cast

structure Obstruction (p q M B x y z u v : ℕ) (c : ℚ) where
  a : ℤ
  b : ℤ
  eq : FractionAt a b c
  non : a ≠ b
  den : b.natAbs ≤ M^u
  small : a.natAbs * M^v ≤ B*M^z
  left : ∃ i : ℕ, M^x ≤ p^i ∧ ((p^i:ℕ):ℤ) ∣ a
  right : ∃ j : ℕ, B*M^y ≤ q^j ∧ ((q^j:ℕ):ℤ) ∣ a-b

variable {p q M B x y z u v : ℕ} {c : ℚ}

theorem mergeFailure {y' x' x₀ y₀ : ℕ}
    (l : Obstruction p q M B x y' (x+y') 3 36 c)
    (r : Obstruction p q M B x' y (x'+y) 3 36 c)
    (t : Obstruction p q M B x₀ y₀ z 3 36 c) :
    Nonempty (Obstruction p q M B x y z 9 30 c) := by
  let a := t.a*l.b*r.b
  let b := t.b*l.b*r.b
  have nb : b ≠ 0 := mul_ne_zero (mul_ne_zero t.eq.1 l.eq.1) r.eq.1
  have eq : FractionAt a b c := by
    refine ⟨nb,?_⟩
    rw [← t.eq.2,div_eq_div_iff (by exact_mod_cast nb) (by exact_mod_cast t.eq.1)]
    unfold a b
    push_cast
    ring
  refine ⟨⟨a,b,eq,?_,?_,?_,?_,?_⟩⟩
  · intro h
    exact t.non (mul_right_cancel₀ l.eq.1 (mul_right_cancel₀ r.eq.1 h))
  · unfold b
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul t.den l.den) r.den).trans_eq (by ring)
  · unfold a
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left t.a.natAbs l.den) r.den)).trans (by rw [show t.a.natAbs*M^3*M^3*M^30 = t.a.natAbs*M^36 by ring];exact t.small)
  · obtain ⟨i,hi,di⟩ := l.left
    refine ⟨i,hi,?_⟩
    rw [show a = l.a*t.b*r.b by unfold a;rw [(sameFraction t.eq l.eq).mp rfl]]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left di _) _
  · obtain ⟨j,hj,dj⟩ := r.right
    refine ⟨j,hj,?_⟩
    have e := (sameFraction t.eq r.eq).mp rfl
    have g : a-b = (r.a-r.b)*t.b*l.b := by
      unfold a b
      rw [mul_right_comm t.a,e]
      ring
    rw [g]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dj _) _

theorem relaxFailure (hm : 2 ≤ M) (h : Obstruction p q M B x y z 9 30 c)
    {i j : ℕ} (a : i ≤ x) (b : j ≤ y) (e : z ≤ i+j+3) :
    Nonempty (Obstruction p q M B i j (i+j) 9 27 c) := by
  have m : 0 < M := by omega
  refine ⟨⟨h.a,h.b,h.eq,h.non,h.den,?_,?_,?_⟩⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos m 3)
    rw [mul_assoc,← pow_add,mul_assoc B,← pow_add]
    exact h.small.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right m e))
  · obtain ⟨n,k,t⟩ := h.left
    exact ⟨n,(Nat.pow_le_pow_right m a).trans k,t⟩
  · obtain ⟨n,k,t⟩ := h.right
    exact ⟨n,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right m b)).trans k,t⟩

theorem noLeftEdge (hm : 2 ≤ M) (hb : M^36 ≤ B)
    (h : Obstruction p q M B 0 y (0+y) 9 27 c) : False := by
  obtain ⟨j,hj,dj⟩ := h.right
  have lo := hj.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr h.non))
    (Int.natCast_dvd.mp dj))
  have g : h.a.natAbs*M^27 ≤ B*M^y := by simpa using h.small
  have d : h.b.natAbs*M^27 ≤ B*M^y := by
    exact (Nat.mul_le_mul_right _ h.den).trans (by
      rw [← pow_add]
      exact hb.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))
  have e := (Nat.mul_le_mul_right (M^27) (lo.trans (Int.natAbs_sub_le _ _)))
  rw [add_mul] at e
  have a : 3 ≤ M^27 := le_trans (by decide : 3 ≤ 2^27) (Nat.pow_le_pow_left hm _)
  have f := Nat.mul_le_mul_left (B*M^y) a
  have bp : 0 < B := lt_of_lt_of_le (pow_pos (by omega) _) hb
  have pos := Nat.mul_pos bp (pow_pos (show 0 < M by omega) y)
  omega

theorem commonPower {p b i j : ℕ} {a d : ℤ} (h : b ≤ p^i) (k : b ≤ p^j)
    (u : ((p^i:ℕ):ℤ) ∣ a) (v : ((p^j:ℕ):ℤ) ∣ d) :
    ∃ n : ℕ, b ≤ p^n ∧ ((p^n:ℕ):ℤ) ∣ a ∧ ((p^n:ℕ):ℤ) ∣ d := by
  rcases le_total i j with e|e
  · exact ⟨i,h,u,(Int.natCast_dvd_natCast.mpr (pow_dvd_pow p e)).trans v⟩
  · exact ⟨j,k,(Int.natCast_dvd_natCast.mpr (pow_dvd_pow p e)).trans u,v⟩

theorem labelDisjoint (hm : 2 ≤ M) (cop : p.Coprime q) {f : ℚ}
    (g : Obstruction p q M B x y (x+y) 9 27 c)
    (h : Obstruction p q M B x y (x+y) 9 27 f) : c = f := by
  obtain ⟨i,hi,gi⟩ := g.left
  obtain ⟨j,hj,hj'⟩ := h.left
  obtain ⟨r,hr,gr,hr'⟩ := commonPower hi hj gi hj'
  obtain ⟨a,ha,ga⟩ := g.right
  obtain ⟨b,hb,hb'⟩ := h.right
  obtain ⟨s,hs,gs,hs'⟩ := commonPower ha hb ga hb'
  rw [sameFraction g.eq h.eq]
  by_contra ne
  let d := g.a*h.b-h.a*g.b
  have pd : p^r ∣ d.natAbs := Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_left gr _)
    (dvd_mul_of_dvd_left hr' _))
  have qd : q^s ∣ d.natAbs := by
    rw [show d = (g.a-g.b)*h.b-(h.a-h.b)*g.b by unfold d;ring]
    exact Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_left gs _) (dvd_mul_of_dvd_left hs' _))
  have lower : B*M^(x+y) ≤ d.natAbs := by
    rw [pow_add,← mul_assoc,mul_right_comm]
    exact (Nat.mul_le_mul hs hr).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne))
      ((cop.symm.pow s r).mul_dvd_of_dvd_of_dvd qd pd))
  have upper := Nat.mul_le_mul_right (M^27) (show d.natAbs ≤ _ from Int.natAbs_sub_le _ _)
  rw [add_mul,Int.natAbs_mul,Int.natAbs_mul,mul_right_comm _ h.b.natAbs,
    mul_right_comm _ g.b.natAbs] at upper
  have e := (Nat.mul_le_mul g.small h.den).trans (Nat.mul_le_mul_right _ lower)
  have e' := (Nat.mul_le_mul h.small g.den).trans (Nat.mul_le_mul_right _ lower)
  have k : 2*M^9 < M^27 := by
    rw [show 27 = 18+9 from rfl,pow_add]
    exact Nat.mul_lt_mul_of_pos_right ((show 2 < 2^18 by decide).trans_le
      (Nat.pow_le_pow_left hm _)) (pow_pos (by omega) _)
  have t := Nat.mul_lt_mul_of_pos_left k (show 0 < d.natAbs from Int.natAbs_pos.mpr (sub_ne_zero.mpr ne))
  rw [mul_left_comm] at t
  omega
end ArticleI
