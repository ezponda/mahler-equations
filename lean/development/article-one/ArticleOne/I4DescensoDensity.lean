import ArticleOne.I4DescensoSieve
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real
open scoped Classical
noncomputable section

theorem polylogCost (C l : ℕ) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, (↑(C*(Nat.log 2 (Q^2)+1)^l):ℝ) ≤ (Q:ℝ)^δ := by
  let A := 3 / log 2
  have lp : 0 < log 2 := log_pos (by norm_num)
  let c := (C:ℝ)*A^l+1
  have cp : 0 < c := by unfold c A; positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (l:ℝ) dp).bound (show 0 < 1/c by positivity))]
    with Q large bound
  have q : (2:ℝ) ≤ Q := by exact_mod_cast large
  have qp : (0:ℝ) < Q := by linarith
  have lq : log 2 ≤ log Q := log_le_log (by norm_num) q
  have p : (2:ℝ)^(Nat.log 2 (Q^2)) ≤ (Q:ℝ)^2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show Q^2 ≠ 0 by exact pow_ne_zero 2 (by omega))
  have h := log_le_log (by positivity) p
  rw [log_pow,log_pow] at h
  norm_num at h
  have le : (↑(Nat.log 2 (Q^2)+1):ℝ) ≤ A*log Q := by
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ lp,Nat.cast_add,Nat.cast_one]
    nlinarith
  simp only [Real.rpow_natCast] at bound
  rw [Real.norm_of_nonneg (pow_nonneg (lp.le.trans lq) _),
    Real.norm_of_nonneg (rpow_nonneg qp.le _),div_mul_eq_mul_div,one_mul,le_div_iff₀ cp] at bound
  rw [Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le l) (Nat.cast_nonneg C)).trans
  rw [mul_pow]
  unfold c at bound
  nlinarith [pow_nonneg (lp.le.trans lq) l]

theorem widthCost (S : Alphabet) (B M N : ℕ) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, ∀ T : Finset ℕ, T.card ≤ B →
      (↑(N*(M*(2*(T ×ˢ Plan.allowed S (Q^2)).card+3)+1)):ℝ) ≤ (Q:ℝ)^δ := by
  filter_upwards [polylogCost (N*(M*(2*B+3)+1)) S.card dp] with Q bound
  intro T small
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  let K := Nat.log 2 (Q^2)+1
  have cnt : (Plan.allowed S (Q^2)).card ≤ K^S.card := by
    apply smoothDilationCard S _ K (fun s hs => (mem_filter.mp hs).2.2)
    intro s hs
    exact ⟨(mem_filter.mp hs).2.1,lt_of_le_of_lt (Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp hs).1)) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)⟩
  rw [card_product,mul_assoc N]
  apply Nat.mul_le_mul_left
  have kp : 1 ≤ K^S.card := Nat.one_le_pow _ _ (by unfold K; omega)
  have card := Nat.mul_le_mul small cnt
  change M*(2*(_ * _)+3)+1 ≤ (M*(2*B+3)+1)*K^S.card
  rw [add_mul,one_mul,mul_assoc M]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith)) kp
end
end I4Descenso
