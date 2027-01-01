import Core.CycleLift175
namespace II175
open II106
variable {C I : Type} [Field C] {q l m n u k : ℕ} {x : Cˣ} {A B : Polynomial C}

theorem cycleRepeat (hx : Period q x k) (h : ℕ) :
    cyc q A m x (k*h) = h * cyc q A m x k := by
  have rep (b : ℕ) : x^(q^(k*b)) = x := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,hx.2]
  induction h with
  | zero => simp [cyc]
  | succ h ih =>
    rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul,← ih]
    unfold cyc
    rw [Finset.sum_range_add]
    simp only [pow_add, pow_mul x, rep]

theorem cycleScale (A : Polynomial C) :
    cyc q A (u*m) x k = cyc q A m (x^u) k := by
  unfold cyc
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_mul,← pow_mul x, mul_comm _ u, pow_mul x]

variable [IsAlgClosed C] [Fact l.Prime] [CharP C l]
theorem distinctScale (hq : 2 ≤ q) (hu : valid l q u) (d : Distinct q A B m n) :
    Distinct q A B (u*m) (u*n) := by
  intro r
  obtain ⟨x,k,hx,ne⟩ := d r
  obtain ⟨y,⟨j,hj⟩,e,_⟩ := periodicLift hq ⟨k,hx⟩ hu
  refine ⟨y,k*j,⟨Nat.mul_pos hx.1 hj.1,?_⟩,?_⟩
  · rw [mul_comm k j]
    clear ne hx
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,pow_add,pow_mul,ih,hj.2]
  · rw [cycleScale,cycleScale,e,cycleRepeat hx,cycleRepeat hx,mul_left_comm r]
    exact fun h => ne (mul_left_cancel₀ (by exact_mod_cast hj.1.ne' : (j:ℚ) ≠ 0) h)

def Greatest (q : ℕ) (A : Polynomial C) (T : ℕ) :=
  ∃ x : Cˣ, Periodic q x ∧ A.eval (x:C) = 0 ∧ orderOf x = T ∧
    ∀ y : Cˣ, Periodic q y → A.eval (y:C) = 0 → orderOf y ≤ T

variable {T : ℕ}

theorem attain (hq : 2 ≤ q) (gt : Greatest q A T) (hm : valid l q m) :
    ∃ (y : Cˣ) (k : ℕ), Period q y k ∧ cyc q A m y k ≠ 0 ∧ orderOf y = m*T := by
  obtain ⟨x,hx,h,rfl,top⟩ := gt
  have ha : A ≠ 0 := by
    intro e
    have hu : valid l q (q*l+1) := ⟨by omega,by simp [Nat.coprime_comm]⟩
    obtain ⟨z,hz,_,o⟩ := periodicLift hq hx hu
    have b := top z hz (by simp [e])
    rw [o,add_mul,one_mul] at b
    have hp := (cycleOrder hq hx).1
    have hl := (Fact.out : l.Prime).pos
    have : 0 < q*l*orderOf x := by positivity
    omega
  obtain ⟨y,⟨k,hk⟩,e,o⟩ := periodicLift hq hx hm
  refine ⟨y,k,hk,ne_of_gt ?_,o⟩
  apply Finset.sum_pos' (fun i _ => by positivity)
  refine ⟨0,Finset.mem_range.mpr hk.1,?_⟩
  rw [pow_zero,pow_one,e]
  exact_mod_cast (Polynomial.rootMultiplicity_pos ha).mpr h

omit [IsAlgClosed C] in
theorem upper (hq : 2 ≤ q) (gt : Greatest q A T) (hm : 0 < m)
    (hx : Period q x k) (ne : cyc q A m x k ≠ 0) : orderOf x ≤ m*T := by
  obtain ⟨_,_,_,_,top⟩ := gt
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  let z := x^(q^j)
  have he : A.eval ((z^m : Cˣ):C) = 0 := by
    by_contra ht
    exact hj (by rw [Polynomial.rootMultiplicity_eq_zero ht,Nat.cast_zero])
  have per : Periodic q (z^m) := by
    refine ⟨k,hx.1,?_⟩
    unfold z
    rw [← pow_mul, mul_comm m, pow_mul, ← pow_mul x, mul_comm (q^j), pow_mul, hx.2]
  have c := (cycleOrder hq ⟨k,hx⟩).2
  have ord : orderOf z = orderOf x := (IsPrimitiveRoot.orderOf z).unique
    ((IsPrimitiveRoot.orderOf x).pow_of_coprime _ (c.pow_left j))
  rw [← ord]
  apply le_trans _ (Nat.mul_le_mul_left m (top _ per he))
  exact Nat.le_of_dvd (Nat.mul_pos hm (cycleOrder hq per).1)
    (orderOf_dvd_of_pow_eq_one (by rw [pow_mul,pow_orderOf_eq_one]))

omit [Fact l.Prime] in
theorem ratioSites {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : valid l q m)
    (e : m*a = n*b) :
    ∃ u, valid l q u ∧ m = u*(b/a.gcd b) ∧ n = u*(a/a.gcd b) := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have eq : m*(a/g) = n*(b/g) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_assoc,mul_assoc n,Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a b),e]
  have dvd : b/g ∣ m := (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_right
    (by rw [eq]; exact dvd_mul_left _ _)
  obtain ⟨u,eu⟩ := dvd
  rw [mul_comm] at eu
  have hp : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  refine ⟨u,⟨Nat.pos_of_dvd_of_pos (by rw [eu]; exact dvd_mul_right _ _) hm.1,
    Nat.Coprime.of_dvd_left (by rw [eu]; exact dvd_mul_right _ _) hm.2⟩,eu,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [← eq,eu,mul_right_comm]

theorem finiteCycles (hq : 2 ≤ q) (A : I → Polynomial C) (T : I → ℕ)
    (gt : ∀ i, Greatest q (A i) (T i))
    (tests : ∀ i j, i ≠ j → Distinct q (A i) (A j)
      (T j / (T i).gcd (T j)) (T i / (T i).gcd (T j))) : H1 l q A := by
  have pos (i : I) : 0 < T i := by
    obtain ⟨x,hx,_,e,_⟩ := gt i
    exact e ▸ (cycleOrder hq hx).1
  constructor
  · intro i m hm
    obtain ⟨x,k,hx,ne,_⟩ := attain hq (gt i) hm
    exact ⟨x,k,hx,ne⟩
  intro i m j n hm hn ne r
  by_contra! h
  obtain ⟨x,k,hx,nx,ox⟩ := attain hq (gt i) hm
  obtain ⟨y,p,hy,ny,oy⟩ := attain hq (gt j) hn
  rw [h x k hx] at nx
  have e : m*T i = n*T j := by
    apply le_antisymm
    · rw [← ox]
      exact upper hq (gt j) hn.1 hx (right_ne_zero_of_mul nx)
    · rw [← oy]
      exact upper hq (gt i) hm.1 hy (by rw [h y p hy]; exact mul_ne_zero (left_ne_zero_of_mul nx) ny)
  have ij : i ≠ j := by
    rintro rfl
    exact ne (by rw [Nat.eq_of_mul_eq_mul_right (pos i) e])
  obtain ⟨u,hu,rfl,rfl⟩ := ratioSites (pos i) (pos j) hm e
  obtain ⟨z,t,hz,hnz⟩ := distinctScale hq hu (tests i j ij) r
  exact hnz (h z t hz)

theorem singleCycles [Subsingleton I] (hq : 2 ≤ q) (A : I → Polynomial C) (T : I → ℕ)
    (gt : ∀ i, Greatest q (A i) (T i)) : H1 l q A :=
  finiteCycles hq A T gt fun i j ne => (ne (Subsingleton.elim i j)).elim

omit [IsAlgClosed C] in
theorem greatestExists (ha : A ≠ 0) (h : ∃ x : Cˣ, Periodic q x ∧ A.eval (x:C) = 0) :
    ∃ T, Greatest q A T := by
  classical
  let S := {x : Cˣ | Periodic q x ∧ A.eval (x:C) = 0}
  have sub (x : Cˣ) (hx : x ∈ S) : (x:C) ∈ A.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ha).mpr hx.2)
  have fin : S.Finite := (A.roots.toFinset.finite_toSet.preimage
    (Set.injOn_of_injective Units.val_injective)).subset (fun x hx => sub x hx)
  obtain ⟨x,hx,maxi⟩ := Set.Finite.exists_maximalFor (fun x : Cˣ => orderOf x) S fin h
  exact ⟨_,x,hx.1,hx.2,rfl,fun y hy e => le_of_not_gt fun lt =>
    lt.not_ge (maxi (show y ∈ S from ⟨hy,e⟩) lt.le)⟩

end II175
