import Core.Clock250
noncomputable section
namespace II251
open II250 II175 Finset
variable {C : Type} [Field C] {q p m n t l : ℕ} {x : Cˣ}
theorem outside (p a m n : ℕ) (hp : p.Prime) (ha : 0 < a)
    (q : ℕ) (x : Cˣ) (t : ℕ) (u : Cˣ →₀ ℚ) :
    ∃ N : ℕ, 0 < N ∧ m ≤ N*a ∧ n ≤ N*a ∧ ∀ z : Cˣ, orderOf z = p^(N*a) →
      ∀ r < a, trace q x t u (z^(p^r)) = 0 := by
  let B := (range t).sup fun i => u.support.sup fun y => orderOf ((x^(q^i))⁻¹*y)
  let N := B+a+m+n
  have H : N ≤ N*a := Nat.le_mul_of_pos_right _ ha
  unfold N at H
  refine ⟨N,by unfold N;omega,by unfold N;omega,by unfold N;omega,?_⟩
  intro z hz r hr
  apply sum_eq_zero
  intro i hi
  by_contra h
  have L : orderOf ((x^(q^i))⁻¹*(x^(q^i)*z^(p^r))) ≤ B :=
    (le_sup (s:=u.support) (f:=fun y => orderOf ((x^(q^i))⁻¹*y)) (Finsupp.mem_support_iff.mpr h)).trans
      (le_sup (f:=fun i => u.support.sup fun y => orderOf ((x^(q^i))⁻¹*y)) hi)
  rw [inv_mul_cancel_left] at L
  have e : orderOf (z^(p^r)) = p^(N*a-r) := by
    rw [orderOf_pow_of_dvd _ (show p^r ∣ orderOf z by
      rw [hz]; exact pow_dvd_pow _ (by unfold N;omega)),hz]
    · conv_lhs => lhs; rw [← Nat.sub_add_cancel (by unfold N;omega : r ≤ N*a),pow_add]
      rw [Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    exact pow_ne_zero _ hp.ne_zero
  rw [e] at L
  have lt : N*a-r < p^(N*a-r) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  unfold N at *
  omega
variable [IsAlgClosed C] [Fact l.Prime] [CharP C l]
theorem existsRoot (hp : p.Prime) (cp : p.Coprime l) (d : ℕ) :
    ∃ z : Cˣ, orderOf z = p^d := by
  let : NeZero (p^d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have nz : (p:C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    exact (Fact.out : l.Prime).coprime_iff_not_dvd.mp cp.symm
  let : NeZero ((p^d:ℕ):C) := ⟨by rw [Nat.cast_pow];exact pow_ne_zero _ nz⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C (p^d)
  exact ⟨Units.mk0 z (hz.ne_zero (pow_ne_zero _ hp.ne_zero)),
    (IsPrimitiveRoot.coe_units_iff.mp hz).eq_orderOf.symm⟩
theorem slope (hx : Period q x t) (A B : Cˣ → ℚ)
    (ca : clean q (x^m) t A) (cb : clean q (x^n) t B)
    (u : Cˣ →₀ ℚ) (eq : ∀ y, A (y^m) - B (y^n) = u (y^q) - u y)
    (nz : trace q (x^m) t A 1 ≠ 0)
    (hp : p.Prime) (cp : p.Coprime l) (ha : 0 < q.factorization p)
    (hq : 0 < q) (hm : 0 < m) (hn : 0 < n) :
    let s := trace q x t u 1 / trace q (x^m) t A 1
    (∃ i : ℤ, s = i) ∧ (q.factorization p : ℚ)*s =
      (m.factorization p : ℚ) - (n.factorization p : ℚ) := by
  intro s
  let a := q.factorization p
  obtain ⟨N,_,lm,ln,out⟩ := outside p a (m.factorization p) (n.factorization p) hp ha q x t u
  obtain ⟨z,hz⟩ := existsRoot (C:=C) hp cp (N*a)
  have E (r : ℕ) (hr : r < a) :
      s = clock N a r (m.factorization p) - clock N a r (n.factorization p) :=
    (div_eq_iff nz).mpr (elapsed hx A B ca cb u eq hp hq hm hn N z hz r (out z hz r hr))
  constructor
  · obtain ⟨i,hi⟩ := integral N a 0 (m.factorization p)
    obtain ⟨j,hj⟩ := integral N a 0 (n.factorization p)
    exact ⟨i-j,by rw [E 0 ha,hi,hj,Int.cast_sub]⟩
  have H := sum_congr (s₁:=range a) rfl (fun r hr => E r (mem_range.mp hr))
  simpa only [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,clock,
    count a N _ lm,count a N _ ln,mul_one,a] using H
open II249
theorem noSlope (hq : 2 ≤ q) (hm : 0 < m) (hn : 0 < n)
    (im : ¬ q ∣ m) (in' : ¬ q ∣ n) (s : ℚ) (int : ∃ i : ℤ, s = i)
    (H : ∀ p ∈ q.primeFactors, (q.factorization p : ℚ)*s =
      (m.factorization p : ℚ) - (n.factorization p : ℚ)) :
    part q m = part q n := by
  obtain ⟨i,rfl⟩ := int
  have one (a b : ℕ) (ind : ¬ q ∣ a) (pos : 0 < a) (j : ℕ)
      (E : ∀ p ∈ q.primeFactors, (q.factorization p : ℚ)*j =
        (a.factorization p : ℚ) - (b.factorization p : ℚ)) : j = 0 := by
    by_contra z
    apply ind
    rw [← Nat.factorization_le_iff_dvd (by omega : q ≠ 0) pos.ne']
    intro p
    by_cases h : p ∈ q.primeFactors
    · have h' := (eq_sub_iff_add_eq.mp (E p h))
      have X : q.factorization p * j + b.factorization p = a.factorization p := by exact_mod_cast h'
      exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)).trans (by omega)
    rw [Finsupp.notMem_support_iff.mp (show p ∉ q.factorization.support from h)]
    exact Nat.zero_le _
  have z : i = 0 := by
    rcases le_total 0 i with Hi|Hi
    · have v := one m n im hm i.toNat (by intro p hp; rw [← Int.cast_natCast i.toNat,Int.toNat_of_nonneg Hi]; exact H p hp)
      omega
    have v := one n m in' hn (-i).toNat (by
      intro p hp
      rw [← Int.cast_natCast (-i).toNat,Int.toNat_of_nonneg (by omega : 0 ≤ -i),Int.cast_neg,mul_neg,H p hp]
      ring)
    omega
  subst i
  apply prod_congr rfl
  intro p hp
  have h := H p hp
  simp only [Int.cast_zero,mul_zero,eq_comm (a:=(0:ℚ)),sub_eq_zero,Nat.cast_inj] at h
  rw [h]
end II251
