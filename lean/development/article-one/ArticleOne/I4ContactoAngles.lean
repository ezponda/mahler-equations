import ArticleOne.I4ContactoTriangles
open Real
namespace I4Contacto.Angles
variable {p q i j : ℕ}

theorem bezout (cop : p.Coprime q) (i j : ℕ) :
    ∃ A B : ℤ, A*(q:ℤ)^j-B*(p:ℤ)^i=1 := by
  have g := Nat.gcd_eq_gcd_ab (q^j) (p^i)
  rw [(cop.symm.pow_left j |>.pow_right i).gcd_eq_one,Nat.cast_one,Nat.cast_pow,Nat.cast_pow] at g
  exact ⟨Nat.gcdA (q^j) (p^i),-Nat.gcdB (q^j) (p^i),by linear_combination -g⟩

lemma nontrivial (w : Witness p q) (hp : w.b < p^w.i) (hq : w.b < q^w.j) :
    w.a ≠ 0 ∧ w.a ≠ w.b := by
  constructor
  · intro h
    have d := w.dq
    rw [h,zero_sub,dvd_neg,Int.natCast_dvd_natCast] at d
    exact hq.not_ge (Nat.le_of_dvd w.pos d)
  intro h
  have d := w.dp
  rw [h,Int.natCast_dvd_natCast] at d
  exact hp.not_ge (Nat.le_of_dvd w.pos d)

def admissible (H : ℕ) (ε θ : ℝ) :=
  ∀ h : ℕ, 0 < h → h ≤ H → ∀ k : ℤ, ε < |h*θ-k|

theorem failure {A B : ℤ} (bez : A*(q:ℤ)^j-B*(p:ℤ)^i=1)
    {H : ℕ} {ε : ℝ} (hp : H < p^i) (hq : H < q^j)
    (scale : 1 ≤ (p:ℝ)^i*q^j*ε) (bad : ¬ admissible H ε (A/(p:ℝ)^i)) :
    ∃ w : Witness p q, w.i=i ∧ w.j=j ∧ w.b ≤ H ∧ w.a ≠ 0 ∧ w.a ≠ w.b ∧
      |(w.a:ℝ)| ≤ 2*(p:ℝ)^i*q^j*ε*w.b := by
  unfold admissible at bad
  push Not at bad
  obtain ⟨h,pos,le,k,small⟩ := bad
  let w := failedWitness i j h pos A B k bez
  obtain ⟨u,v⟩ := nontrivial w (le.trans_lt hp) (le.trans_lt hq)
  refine ⟨w,rfl,rfl,le,u,v,?_⟩
  have e : w.a = h-(h*A-k*(p:ℤ)^i)*(q:ℤ)^j := by
    change (p:ℤ)^i*(k*(q:ℤ)^j-h*B) = _
    linear_combination h * bez
  rw [e]
  push_cast
  exact failureBound (by exact_mod_cast (Nat.zero_le H).trans_lt hp)
    (by exact_mod_cast (Nat.zero_le H).trans_lt hq) (by exact_mod_cast pos) scale small
