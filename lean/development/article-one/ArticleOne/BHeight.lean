import ArticleOne.BDenominator
noncomputable section
namespace I6B
open ArticleI I4Base MvPolynomial
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I : Type} [Fintype I]

theorem poly_sample (P : MvPolynomial S K) (l : P.totalDegree ≤ D)
    {n T : ℕ} (p : 0 < T) (small : ∀ i : S, ν n i ≤ T) :
    ‖embed (eval (fun g : S => (ν n g : K)) P)‖ ≤ mass P * (T : ℝ)^D := by
  rw [eval_eq,map_sum,mass,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [map_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [map_prod,norm_prod]
  calc
    _ ≤ ∏ i ∈ m.support, (T : ℝ) ^ m i := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast]
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast small i) _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ T from p)) ((le_totalDegree hm).trans l)

theorem Weight.sample_bound (a : Weight S M b D) {n T : ℕ} (p : 0 < T) (small : ∀ i : S, ν n i ≤ T) :
    ‖embed (a.seq n)‖ ≤ a.massBound * (T : ℝ)^D := by
  have pos (P : MvPolynomial S K) : 0 ≤ mass P :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases z : n = 0
  · have H : 0 ≤ a.massBound :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pos _
    rw [Weight.seq,ite_eq_left z,map_zero,norm_zero]
    positivity
  have bound (r τ) : mass (a.A r τ) ≤ a.massBound := by
    exact (Finset.single_le_sum (f := fun t => mass (a.A r t)) (fun _ _ => pos _)
      (Finset.mem_univ τ)).trans (Finset.single_le_sum (f := fun j => ∑ t, mass (a.A j t))
        (fun _ _ => Finset.sum_nonneg fun _ _ => pos _) (Finset.mem_univ r))
  rw [Weight.seq,ite_eq_right z]
  exact (poly_sample _ (a.bound _ _) p small).trans
    (mul_le_mul_of_nonneg_right (bound _ _) (by positivity))

theorem lift_small (a : Weight S M b D) (hs : Bases S) (int : Integral a)
    {C T n j : ℕ} (mass : a.massBound ≤ C) (pj : generated S j)
    (p : 0 < T) (hn : 0 < n) (small : ∀ i : S, ν n i ≤ T) :
    ∃ z : ℕ, (z : K) = liftSeq j a.seq n ∧ z ≤ C*T^D := by
  by_cases d : j ∣ n
  · obtain ⟨v,rfl⟩ := pj
    obtain ⟨m,rfl⟩ := d
    have pm := Nat.pos_of_mul_pos_left hn
    obtain ⟨z,hz⟩ := int m
    refine ⟨z,by simp [liftSeq,Nat.mul_div_cancel_left _ (dil_pos hs v),hz],?_⟩
    have bd := a.sample_bound (n := m) p (fun i =>
      (Nat.le_add_left _ (v i)).trans ((dil_shift hs v pm i).symm.le.trans (small i)))
    rw [hz,map_natCast,Complex.norm_natCast] at bd
    exact_mod_cast bd.trans (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ (T : ℝ)^D))
  exact ⟨0,by simp [liftSeq,d],Nat.zero_le _⟩

theorem sampled_lift (a : Weight S M b D) (hs : Bases S) (int : Integral a)
    {C T j L : ℕ} (mass : a.massBound ≤ C) (pj : generated S j)
    (p : 0 < T) {e : S → ℕ} (bd : ∀ i, e i + b*(D+1) ≤ T)
    (v : Weight S L b D) (eq : v.seq = liftSeq j a.seq) :
    sampled e (C*T^D) v := by
  intro x
  obtain ⟨z,hz,bz⟩ := lift_small a hs int mass pj p x.hn (fun i => (x.left i).le.trans (bd i))
  obtain ⟨w,hw,bw⟩ := lift_small a hs int mass pj p x.hm (fun i => (x.right i).le.trans (bd i))
  refine ⟨(z : ℤ)-w,?_,by omega⟩
  simp [Sample.diff,eq,← hz,← hw]
end I6B
