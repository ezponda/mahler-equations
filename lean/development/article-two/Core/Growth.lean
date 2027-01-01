import Core.Dyadic
noncomputable section
namespace II108
open II105 II106 II107 PowerSeries Finset
variable {K : Type} [Field K] [NumberField K]
    {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
theorem jetGrowth (i : I) (x : K × K) (g : G i) (f : Germ K) (h : solves t i x g f)
    (hq : 2 ≤ q) (r s : ℕ) : grows (hassePair r s f) := by
  let U := (fun m : ℕ × ℕ => hassePair m.1 m.2 f) ''
    (Set.Iic r ×ˢ Set.Iic s)
  have fin : U.Finite := ((Set.finite_Iic r).prod (Set.finite_Iic s)).image _
  have mem (a b : ℕ) (ha : a ≤ r) (hb : b ≤ s) : hassePair a b f ∈ U :=
    ⟨(a,b),⟨ha,hb⟩,rfl⟩
  have zero : fast U 0 := fast.zero
  have all : ∀ F ∈ U, fast U F := by
    rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    change a ≤ r at ha
    change b ≤ s at hb
    change fast _ (hassePair a b f)
    rw [pairEq t i x g f h a b]
    apply fast.add
    · split
      · exact (fixedBox.source t i g).fastAt
      · exact zero
    apply fast.sum
    intro d hd
    have big := letter t i hq d hd
    have nz : q*d ≠ 0 := by omega
    rw [pairBranch]
    simp only [II106.subst,dif_pos nz,hasse_expandParameters]
    apply fast.add
    · apply fast.add
      · exact (fast.shift (mem a b ha hb) _ big).poly _
      · split
        · exact (fast.shift (mem (a-1) b (by omega) hb) _ big).poly _
        · exact zero
    · split
      · exact (fast.shift (mem a (b-1) ha (by omega)) _ big).poly _
      · exact zero
  apply closeBox fin _ all (mem r s le_rfl le_rfl)
  rintro _ ⟨⟨a,b⟩,_,rfl⟩
  exact h.1 a b

theorem grows.jet {f : PowerSeries K} (h : grows f) (j : ℕ) : grows (theta^[j] f) := by
  obtain ⟨A,B,ha,hb,hf⟩ := h
  refine ⟨2^j*A,B,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by decide)) ha,hb,?_⟩
  intro k n hn
  rw [coeff_theta_iterate]
  have bd : bounded (n^j) 1 ((n:K)^j) := by
    constructor
    · intro τ
      simp [norm_pow]
    · rw [Nat.cast_one,one_mul]; exact (isIntegral_natCast (R := ℤ) n).pow _
  have x := bd.mul (hf k n hn)
  rw [one_mul] at x
  apply x.mono _ dvd_rfl
  rw [mul_pow,← pow_mul,Nat.mul_comm j,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by rw [pow_succ];omega) _)

theorem dyadic (T : ℕ) :
    let k := Nat.log 2 (T+1)+1
    T < 2^k ∧ 2^(k+1) ≤ (T+2)^3 ∧ ((k+1:ℕ):ℝ) ≤ 6 * Real.log (T+2) := by
  let k := Nat.log 2 (T+1)+1
  have lt : T < 2^k := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self (by decide) _)
  have bd : 2^(k+1) ≤ (T+2)^3 := by
    have le := Nat.pow_log_le_self 2 (show T+1 ≠ 0 by omega)
    unfold k
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (T+2)*2*2 := by omega
      _ ≤ _ := by ring_nf;omega
  refine ⟨lt,bd,?_⟩
  have l := Real.log_le_log (show (0:ℝ) < 2^(k+1) by positivity)
    (show (2:ℝ)^(k+1) ≤ (T+2:ℝ)^3 by exact_mod_cast bd)
  rw [Real.log_pow,Real.log_pow] at l
  have lb : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by positivity)
    rw [Real.log_inv] at h
    linarith
  change ((k+1:ℕ):ℝ) ≤ _
  push_cast at *
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem toControlled {A B : ℕ} {f : PowerSeries K}
    (h : ∀ k, box k (A^(k+1)) (B^(k+1)) f) :
    controlled B (3*A+6) f := by
  intro T n hn
  let k := Nat.log 2 (T+1)+1
  obtain ⟨lt,bd,lg⟩ := dyadic T
  have x := h k n (hn.trans_lt lt)
  have hs : A^(k+1) ≤ (T+2)^(3*A+6) := by
    calc
      _ ≤ (2^A)^(k+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = (2^(k+1))^A := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ ((T+2)^3)^A := Nat.pow_le_pow_left bd _
      _ ≤ _ := by rw [← pow_mul];exact Nat.pow_le_pow_right (by omega) (by omega)
  have div : k+1 ≤ ⌈(((3*A+6:ℕ):ℝ)+1) * Real.log (T+2)⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    exact le_trans lg (mul_le_mul_of_nonneg_right (by push_cast;linarith [Nat.cast_nonneg (α := ℝ) A])
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])))
  have y := x.mono hs (pow_dvd_pow B div)
  exact ⟨fun τ => by simpa using y.1 τ,by simpa using y.2⟩

theorem paths (hq : 2 ≤ q) : PathEstimate t := by
  intro E _ _ S h
  have hh (f) (hf : f ∈ S) : grows f := by
    obtain ⟨i,x,g,Y,j,r,s,sol,rfl⟩ := h f hf
    exact (jetGrowth t i x g Y sol hq r s).jet j
  obtain ⟨A,B,ha,hb,all⟩ := common S
    (fun f a b => ∀ k, box k (a^(k+1)) (b^(k+1)) f) hh
  refine ⟨B,3*A+6,hb,fun f hf => toControlled ?_⟩
  obtain ⟨a,b,le,dv,hs⟩ := all f hf
  intro k n hn
  exact (hs k n hn).mono (Nat.pow_le_pow_left le _) (pow_dvd_pow_of_dvd dv _)
