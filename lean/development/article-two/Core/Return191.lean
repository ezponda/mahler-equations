import Core.Transport191
noncomputable section
namespace II191.Run
variable {V : Type} [AddCommMonoid V] {q m M : ℕ} (R : Run V q m M)
def cost (q : ℕ) (w : ℝ) (i n : ℕ) : ℝ := (q:ℝ)^i*n*w

def Control (H : ℕ) : Prop :=
  (∀ i n, ¬ R.bad m i n) ∨ (∀ i n, ¬ R.bad M i n) ∨
  ∃ (p s k : ℕ) (w L U C : ℝ), p.Prime ∧ p ∣ q ∧ 0 < w ∧ 0 < L ∧ U ≤ C*L ∧
    (∀ i n, R.bad m i n → L ≤ cost q w i n) ∧
    (∀ i n, R.bad M i n → cost q w i n ≤ U) ∧
    (∀ i n j b, R.bad M i n → R.bad M j b →
      (q^j*b).factorization p ≤ (q^i*n).factorization p + s*q.factorization p) ∧
    (∀ i : ℕ, ((M:ℝ)/m)^i ≤ C*((q:ℝ)*m)^s → i ≤ k) ∧ 1+s+k ≤ H

theorem earlier {h : ℕ} (alive : (R.S h).Nonempty) (i : ℕ) (hi : i ≤ h) :
    (R.S i).Nonempty := by
  induction hi using Nat.decreasingInduction with
  | self => exact alive
  | of_succ j _ ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨n,hn,_⟩ := R.reach j k hk
    exact ⟨n,hn⟩

theorem dies {H h : ℕ} (ctl : R.Control H) (alive : (R.S h).Nonempty)
    (dead : ¬ (R.S (h+1)).Nonempty) : h+1 ≤ H := by
  have bl : R.bad m h (R.low h) := by
    by_contra ok
    exact dead (R.left h alive ok).1
  have br : R.bad M h (R.high h) := by
    by_contra ok
    exact dead (R.right h alive ok).1
  rcases ctl with clear|clear|⟨p,s,k,w,L,U,C,hp,pd,pw,pl,ul,lo,hi,pair,cap,depth⟩
  · exact (clear _ _ bl).elim
  · exact (clear _ _ br).elim
  have pq : (0:ℝ) < q := by exact_mod_cast R.pq
  have pm : (0:ℝ) < m := by exact_mod_cast R.pm
  have one : (1:ℝ) ≤ (q:ℝ)*m := by exact_mod_cast Nat.mul_pos R.pq R.pm
  have bound : (q:ℝ)*m ≤ (q:ℝ)*M := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (R.bounds M R.hi).1) pq.le
  have scale (i n d : ℕ) :
      cost q w (i+1) (n*d) = cost q w i n * ((q:ℝ)*d) := by
    simp only [cost,pow_succ,Nat.cast_mul]
    ring
  have go (i) (ih : i < h) (ok : ¬ R.bad M i (R.high i)) :
      cost q w (i+1) (R.high (i+1)) = cost q w i (R.high i)*((q:ℝ)*M) := by
    rw [(R.right i (R.earlier alive i ih.le) ok).2,scale]
  refine le_trans (delay (l:=fun i => cost q w i (R.low i))
    (r:=fun i => cost q w i (R.high i)) (s:=s) (k:=k)
    one bound pl ul ?_ ?_ ?_ (lo _ _ bl) (hi _ _ br) ?_ ?_) depth
  · intro i ih
    obtain ⟨a,_,b⟩ := R.ends i (R.earlier alive i ih)
    unfold cost
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (b _ a).2) (pow_nonneg pq.le _)) pw.le
  · intro i ih
    by_cases ok : R.bad m i (R.low i)
    · exact Or.inl (lo _ _ ok)
    · right
      rw [(R.left i (R.earlier alive i ih.le) ok).2,scale]
  · intro i ih
    by_cases ok : R.bad M i (R.high i)
    · exact Or.inl (hi _ _ ok)
    exact Or.inr (go i ih ok)
  · intro i ih far
    apply go i ih
    intro bad
    have a := R.valid i _ (R.ends i (R.earlier alive i ih.le)).2.1
    have b := R.valid h _ (R.ends h alive).2.1
    exact far.not_ge (gap hp R.pq pd a.1 b.1 a.2 b.2 (pair _ _ _ _ bad br))
  · intro i H
    apply cap
    rwa [mul_div_mul_left _ _ pq.ne'] at H

theorem theorem61 {H : ℕ} (ctl : R.Control H) (n : ℕ) (hn : H ≤ n) :
    (R.S n = ∅ ↔ R.S H = ∅) := by
  simp only [← Finset.not_nonempty_iff_eq_empty]
  apply not_congr
  refine ⟨fun h => R.earlier h H hn,?_⟩
  intro alive
  induction hn with
  | refl => exact alive
  | @step i hi ih =>
    by_contra dead
    exact (Nat.not_succ_le_self i) ((R.dies ctl ih dead).trans hi)

theorem controlOfZeros (Z : ℕ → Set ℂ) (x : ℂ) (px : 0 < ‖x‖) (hx : ‖x‖ < 1)
    (bad : ∀ d i n, R.bad d i n → 0 < n ∧ x^(q^i*n) ∈ Z d)
    {p s k : ℕ} {L U C : ℝ} (hp : p.Prime) (pd : p ∣ q)
    (pl : 0 < L) (ul : U ≤ C*L)
    (lo : ∀ y ∈ Z m, L ≤ -Real.log ‖y‖) (hi : ∀ y ∈ Z M, -Real.log ‖y‖ ≤ U)
    (pairs : ∀ (t : ℂ), 0 < ‖t‖ → ‖t‖ < 1 → ∀ a b : ℕ, 0 < a → 0 < b →
      a.Coprime b → t^a ∈ Z M → t^b ∈ Z M →
      b.factorization p ≤ a.factorization p + s*q.factorization p)
    (cap : ∀ i : ℕ, ((M:ℝ)/m)^i ≤ C*((q:ℝ)*m)^s → i ≤ k) :
    R.Control (1+s+k) := by
  have E (i n : ℕ) : -Real.log ‖x^(q^i*n)‖ = cost q (-Real.log ‖x‖) i n := by
    rw [norm_pow,Real.log_pow,Nat.cast_mul,Nat.cast_pow,cost,mul_neg]
  refine Or.inr (Or.inr ⟨p,s,k,_,L,U,C,hp,pd,neg_pos.mpr (Real.log_neg px hx),
    pl,ul,?_,?_,?_,cap,le_rfl⟩)
  · intro i n h
    rw [← E]
    exact lo _ (bad _ _ _ h).2
  · intro i n h
    rw [← E]
    exact hi _ (bad _ _ _ h).2
  intro i n j b h h'
  let a := q^i*n
  let d := q^j*b
  let g := a.gcd d
  have pa : 0 < a := Nat.mul_pos (pow_pos R.pq _) (bad _ _ _ h).1
  have pb : 0 < d := Nat.mul_pos (pow_pos R.pq _) (bad _ _ _ h').1
  have pg : 0 < g := Nat.gcd_pos_of_pos_left d pa
  have ea : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)
  have eb : g*(d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right a d)
  have A : 0 < a/g := Nat.div_pos (Nat.le_of_dvd pa (Nat.gcd_dvd_left a d)) pg
  have B : 0 < d/g := Nat.div_pos (Nat.le_of_dvd pb (Nat.gcd_dvd_right a d)) pg
  have P := pairs (x^g) (by rw [norm_pow]; exact pow_pos px _)
    (by rw [norm_pow]; exact pow_lt_one₀ px.le hx pg.ne') _ _ A B
    (Nat.coprime_div_gcd_div_gcd pg)
    (by rw [← pow_mul,ea]; exact (bad _ _ _ h).2)
    (by rw [← pow_mul,eb]; exact (bad _ _ _ h').2)
  change d.factorization p ≤ a.factorization p + _
  conv_lhs => rw [← eb,Nat.factorization_mul pg.ne' B.ne',Finsupp.add_apply]
  conv_rhs => rw [← ea,Nat.factorization_mul pg.ne' A.ne',Finsupp.add_apply,add_assoc]
  exact Nat.add_le_add_left P _
end II191.Run
