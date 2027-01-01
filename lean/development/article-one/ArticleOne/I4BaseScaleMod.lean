import ArticleOne.I4BasePrimorial
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset Filter Real
open scoped Classical

def LcmSmall (T : Alphabet) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, log (cost T n) ≤ δ*n

theorem crossing (T : Alphabet) (N : ℕ) {M : ℝ} (hM : (base T N : ℝ) < M) :
    ∃ n ≥ N, (base T n : ℝ) < M ∧ M ≤ (base T (n+1) : ℝ) := by
  have pos : 0 < M := lt_trans (by exact_mod_cast basePos T N) hM
  have ex : ∃ n : ℕ, N ≤ n ∧ M ≤ (base T n : ℝ) := by
    obtain ⟨n,h,b,l⟩ := ((eventually_ge_atTop N).and ((baseLarge T).and
      (constSmall (log M) (show 0 < log 2 / 2 by positivity)))).exists
    exact ⟨n,h,(log_le_log_iff pos (by exact_mod_cast basePos T n)).mp (l.trans b)⟩
  let k := Nat.find ex
  have h : N ≤ k ∧ M ≤ (base T k : ℝ) := Nat.find_spec ex
  have nk : N < k := lt_of_le_of_ne h.1 (fun e => hM.not_ge (e.symm ▸ h.2))
  refine ⟨k-1,by omega,?_,by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact h.2⟩
  exact lt_of_not_ge (fun a => Nat.find_min ex (show k-1 < k by omega) ⟨by omega,a⟩)

theorem correct {p : ℕ} (hp : p.Prime) {A n : ℕ} {M : ℝ}
    (a : (A:ℝ) < M) (ap : 0 < A) (b : M ≤ (A:ℝ)*(n+1 : ℝ)) :
    ∃ k : ℕ, M ≤ (A:ℝ)*p^k ∧ (A:ℝ)*p^k < p*M ∧ (p:ℝ)^k ≤ p*(n+1:ℝ) := by
  have pos : (0:ℝ) < A := by exact_mod_cast ap
  have pr : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (M/A) pr
  have ex : ∃ k : ℕ, M ≤ (A:ℝ)*p^k := ⟨j,by rw [mul_comm]; exact ((div_lt_iff₀ pos).mp hj).le⟩
  let k := Nat.find ex
  have spec : M ≤ (A:ℝ)*p^k := Nat.find_spec ex
  have kp : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero,mul_one] at spec; exact a.not_ge spec)
  have prev : (A:ℝ)*p^(k-1) < M := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  have small : (A:ℝ)*p^k < p*M := by
    calc
      _ = p*((A:ℝ)*p^(k-1)) := by rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel kp]
      _ < _ := mul_lt_mul_of_pos_left prev (by positivity)
  refine ⟨k,spec,small,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_left_comm (A:ℝ) (p:ℝ)]
  exact small.le.trans (mul_le_mul_of_nonneg_left b (by positivity))

theorem ofLcmSmall {S : Alphabet} (hs : PrimeSet S) {p : ℕ} (hp : p.Prime)
    (out : p ∉ S) (lcm : LcmSmall (insert p S)) : SparseModuli S p := by
  intro ε he
  let T := insert p S
  let δ := ε * log 2 / 6
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((baseLarge T).and
    ((lcm δ hd).and ((logSuccSmall hd).and (constSmall (log p) hd))))
  filter_upwards [eventually_gt_atTop (base T N : ℝ)] with M hM
  obtain ⟨n,hn,a,b⟩ := crossing T N hM
  have step : M ≤ (base T n:ℝ)*(n+1:ℝ) := b.trans (by exact_mod_cast baseStep T n)
  obtain ⟨k,lo,hi,small⟩ := correct hp a (basePos T n) step
  let m := base T n * p^k
  have pos : 0 < m := mul_pos (basePos T n) (pow_pos hp.pos _)
  have cop (q) (hq : q ∈ S) : Nat.Coprime q m :=
    (avoid (hs q hq) (show q ∈ T from mem_insert_of_mem hq) n).mul_right
      (((Nat.coprime_primes (hs q hq) hp).mpr (fun e => out (e ▸ hq))).pow_right k)
  refine ⟨m,pos,by simpa [m] using lo,by simpa [m] using hi,cop,periodPos pos,?_,residues pos cop⟩
  have mp : (0:ℝ) < m := by exact_mod_cast pos
  have cp : (0:ℝ) < cost T n := by exact_mod_cast costPos T n
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have bp : (0:ℝ) < base T n := by exact_mod_cast basePos T n
  have ml : log (base T n) ≤ log m := log_le_log bp (a.le.trans (by simpa [m] using lo))
  obtain ⟨large,lc,ls,lp⟩ := hN n hn
  have pb : (period m : ℝ) ≤ cost T n * (p:ℝ)^k := by
    exact_mod_cast periodBound hp (show p ∈ T from mem_insert_self _ _) n k
  apply pb.trans
  apply (mul_le_mul_of_nonneg_left small cp.le).trans
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul cp.ne' (by positivity),Real.log_mul pp.ne' (by positivity),log_rpow mp]
  unfold δ at lc ls lp
  linarith [mul_le_mul_of_nonneg_left (large.trans ml) he.le]
end I4Base.Moduli
