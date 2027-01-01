import ArticleOne.I4BaseGain
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset Filter Real
open scoped Classical
theorem combine {D z n C L δ Q : ℝ} (cp : 0 < C) (dp : 0 < δ)
    (np : 1 ≤ n) (_zp : 0 ≤ z) (zn : z^4 ≤ n) (small : z*log n ≤ δ/2*n)
    (ll : C ≤ L) (ll' : 120*C^2/δ ≤ L) (ln : log n ≤ 20*L)
    (low : (L/C)^2 ≤ D) (high : (Q-z)*D^2 ≤ (n+1)*D+z^4) :
    Q*log n ≤ δ*n := by
  have lp := cp.trans_le ll
  have d : 1 ≤ D := le_trans (one_le_pow₀ ((one_le_div cp).mpr ll)) low
  have pos : 0 < D := by linarith
  have nd : n ≤ n*D := le_mul_of_one_le_right (by linarith) d
  have q : (Q-z)*D ≤ 3*n := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith [mul_le_mul_of_nonneg_right np pos.le]
  have l : log n ≤ δ/6*D := by
    apply ln.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left low (show 0 ≤ δ/6 by positivity))
    have h := (div_le_iff₀ dp).mp ll'
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h lp.le]
  have h : (Q-z)*log n ≤ δ/2*n := by
    by_cases b : Q-z ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg b (log_nonneg np)).trans (mul_nonneg (by positivity) (zero_le_one.trans np))
    apply le_trans (mul_le_mul_of_nonneg_left l (le_of_not_ge b))
    nlinarith [mul_le_mul_of_nonneg_left q dp.le]
  linarith

theorem tailBound {δ m n : ℝ} (dp : 0 < δ) (mr : 1 ≤ m) (nr : m^20 ≤ n)
    (x : 40/δ ≤ m) (ln : log n ≤ 20*log (m+1)) :
    m^4 * log n ≤ δ/2*n := by
  have pm := zero_lt_one.trans_le mr
  have u := Real.log_le_sub_one_of_pos (show 0 < m+1 by positivity)
  have f : log n ≤ 20*m := by linarith only [ln,u]
  calc
    _ ≤ m^4*(20*m) := mul_le_mul_of_nonneg_left f (by positivity)
    _ ≤ δ/2*m^6 := by
      linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ dp).mp x) (show 0 ≤ m^5 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ mr (by decide : 6 ≤ 20)).trans nr) (by positivity)

set_option maxHeartbeats 1500000 in
theorem saving : PairSaving := by
  intro k kp δ dp
  let C := 6*k+1
  have cp : 0 < (C:ℝ) := by unfold C; positivity
  obtain ⟨B,hb⟩ := exists_nat_gt (max (40/δ) (exp (max (C:ℝ) (120*(C:ℝ)^2/δ))))
  filter_upwards [eventually_ge_atTop ((B+C)^20)] with n hn
  obtain ⟨m,ml,mu⟩ : ∃ m : ℕ, m^20 ≤ n ∧ n < (m+1)^20 := by
    have e : ∃ i : ℕ, n < (i+1)^20 := ⟨n,(Nat.lt_succ_self _).trans_le
      (Nat.le_self_pow (by decide) _)⟩
    refine ⟨Nat.find e,?_,Nat.find_spec e⟩
    cases t : Nat.find e with
    | zero => simp
    | succ i => exact le_of_not_gt (Nat.find_min e (show i < Nat.find e by omega))
  have bm : B+C ≤ m := by
    by_contra! h
    exact (mu.trans_le ((Nat.pow_le_pow_left h 20).trans hn)).false
  have cm : C ≤ m := (Nat.le_add_left _ _).trans bm
  have mp : 1 ≤ m := Nat.le_trans (Nat.succ_pos (6*k)) cm
  have mr : (1:ℝ) ≤ m := by exact_mod_cast mp
  have nr : (m:ℝ)^20 ≤ n := by exact_mod_cast ml
  have np := (one_le_pow₀ mr (n := 20)).trans nr
  have bl : (B:ℝ) ≤ m := by exact_mod_cast (show B ≤ m from (Nat.le_add_right _ _).trans bm)
  have cut := (max_le_iff.mp (hb.le.trans bl))
  have l := max_le_iff.mp ((Real.le_log_iff_exp_le (show (0:ℝ) < ↑(m+1) from Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    (cut.2.trans (by simp)))
  have ln : log n ≤ 20*log ↑(m+1) := by
    have a := Real.log_le_log (show (0:ℝ) < n from zero_lt_one.trans_le np)
      (show (n:ℝ) ≤ (↑(m+1):ℝ)^20 by exact_mod_cast mu.le)
    rwa [Real.log_pow,Nat.cast_ofNat] at a
  let z := m^4
  have sz : (C*m)^2 ≤ z := by
    unfold z
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq m]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ cm) _
  have low := gainLower kp sz
  have e : 6*(k:ℝ)+1 = C := by unfold C; push_cast; rfl
  rw [e] at low
  refine combine cp dp np (Nat.cast_nonneg z) ?_ ?_ l.1 l.2 ln low (sieve kp n z)
  · unfold z
    rw [Nat.cast_pow,← pow_mul]
    exact (pow_le_pow_right₀ mr (by decide : 4*4 ≤ 20)).trans nr
  · unfold z
    rw [Nat.cast_pow]
    rw [Nat.cast_add,Nat.cast_one] at ln
    exact tailBound dp mr nr cut.1 ln

theorem spMod {S : Alphabet} (hs : PrimeSet S) {p : ℕ} (hp : p.Prime)
    (out : p ∉ S) : SparseModuli S p := spModOfSaving saving hs hp out

theorem Good.pow {S : Alphabet} {p m : ℕ} {M ε : ℝ} (h : Good S p M ε m)
    (i : S) : (i.val : ZMod m)^period m = 1 := by
  rw [reducePower (h.coprime _ i.property),Nat.mod_self,pow_zero]
end I4Base.Moduli
