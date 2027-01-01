import Core.Eval
noncomputable section
namespace II107
open PowerSeries II105 II106 Filter
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable {z : ℂ} {U : Set (PowerSeries K)} {f g : PowerSeries K}
def prev (z : ℂ) (U : Set (PowerSeries K)) (n : ℕ) (B : ℝ) :=
  ∀ f ∈ U, ∀ m < n, ‖term z f m‖ ≤ B
def small (z : ℂ) (U : Set (PowerSeries K)) (f : PowerSeries K) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ n B, 0 ≤ B → prev z U n B →
    ‖term z f n‖ ≤ A + ε*B
theorem ofConv (h : conv z f) : small z U f := by
  intro ε hp
  refine ⟨∑' n, ‖term z f n‖,tsum_nonneg (fun n => norm_nonneg (term z f n)),fun n B hb _ => ?_⟩
  exact (h.le_tsum n (fun i _ => norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
theorem small.add (hf : small z U f) (hg : small z U g) : small z U (f+g) := by
  intro ε hp
  obtain ⟨A,ha,h⟩ := hf (ε/2) (by positivity)
  obtain ⟨C,hc,k⟩ := hg (ε/2) (by positivity)
  refine ⟨A+C,by positivity,fun n B hb p => ?_⟩
  rw [show term z (f+g) n = term z f n + term z g n by simp [term,add_mul]]
  exact (norm_add_le _ _).trans (by linarith [h n B hb p,k n B hb p])
theorem small.sum {ι : Type} (s : Finset ι) (a : ι → PowerSeries K)
    (h : ∀ i ∈ s, small z U (a i)) : small z U (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ofConv (by simp [conv,term])
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem small.poly (hf : small z U f) (p : Polynomial K) : small z U (p.toPowerSeries * f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add,add_mul]; exact hp.add hq
  | monomial a c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,mul_assoc]
    intro ε hp
    let D := ‖algebraMap K ℂ c‖ * ‖z‖^a
    have d : 0 ≤ D := by unfold D; positivity
    obtain ⟨A,ha,h⟩ := hf (ε/(D+1)) (by positivity)
    refine ⟨D*A,by positivity,fun n B hb p => ?_⟩
    unfold term
    rw [coeff_C_mul]
    by_cases hn : a ≤ n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm a k,coeff_X_pow_mul,map_mul,norm_mul,norm_mul,norm_pow,pow_add]
      have h' := h k B hb (fun g hg m hm => p g hg m (by omega))
      rw [term,norm_mul,norm_pow] at h'
      have e : D*(ε/(D+1)) ≤ ε := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith
      calc
        _ = D * (‖algebraMap K ℂ (coeff k f)‖ * ‖z‖^k) := by unfold D; ring
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h' d,mul_le_mul_of_nonneg_right e hb]
    · rw [X_pow_dvd_iff.mp (dvd_mul_right (X^a) f) n (by omega)]
      simp only [mul_zero,map_zero,zero_mul,norm_zero]
      positivity

theorem shrink (hz : ‖z‖ < 1) (hf : f ∈ U) (d : ℕ) (hd : 1 < d) :
    small z U (expand d (by omega) f) := by
  intro ε hp
  obtain ⟨N,hN⟩ := (eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg z) hz).eventually (gt_mem_nhds hp)))
  let A := ∑ m ∈ Finset.range (N+1), ‖term z f m‖
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨A,ha,fun n B hb p => ?_⟩
  by_cases hn : d ∣ n
  · obtain ⟨m,rfl⟩ := hn
    have e : ‖term z (expand d (by omega) f) (d*m)‖ = ‖term z f m‖ * ‖z‖^(d*m-m) := by
      simp only [term,coeff_expand_mul,norm_mul,norm_pow,mul_assoc,← pow_add,
        Nat.add_sub_of_le (Nat.le_mul_of_pos_left m (by omega : 0 < d))]
    rw [e]
    by_cases hm : m ≤ N
    · have h : ‖term z f m‖ ≤ A := Finset.single_le_sum (f := fun m => ‖term z f m‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)).trans
        (h.trans (le_add_of_nonneg_right (by positivity)))
    · have big : m+m ≤ d*m := by nlinarith
      rw [mul_comm]
      exact (mul_le_mul (hN _ (by omega : N ≤ d*m-m)).le (p f hf m (by omega))
        (norm_nonneg _) hp.le).trans (le_add_of_nonneg_left ha)
  · rw [term,coeff_expand_of_not_dvd _ _ _ hn,map_zero,zero_mul,norm_zero]
    positivity

theorem uniform (fin : U.Finite) (h : ∀ f ∈ U, small z U f) :
    ∃ B, ∀ n : ℕ, ∀ f ∈ U, ‖term z f n‖ ≤ B := by
  classical
  haveI := fin.fintype
  choose A ha step using fun f : U => h f.val f.property (1/2) (by norm_num)
  let B := ∑ f : U, A f
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => ha i
  refine ⟨2*B,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf
    have le : A ⟨f,hf⟩ ≤ B := Finset.single_le_sum (f := A) (fun i _ => ha i) (Finset.mem_univ _)
    exact (step ⟨f,hf⟩ n (2*B) (by positivity) (fun g hg m hm => ih m hm g hg)).trans (by linarith)
