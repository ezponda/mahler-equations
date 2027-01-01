import ArticleOne.I4ContactoPrices
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section

lemma logScale {H M : ℕ} (pm : 0 < M) (hi : H ≤ 4^M) :
    log (2+H:ℝ) ≤ 3*M := by
  have a : (2:ℝ) ≤ 4^M := (by norm_num : (2:ℝ) ≤ 4^1).trans
    (pow_le_pow_right₀ (by norm_num) pm)
  have l := log_le_log (by positivity : 0 < (2+H:ℝ))
    (show (2+H:ℝ) ≤ 2*4^M by linarith [show (H:ℝ) ≤ 4^M by exact_mod_cast hi])
  rw [log_mul (by norm_num) (by positivity),log_pow,show (4:ℝ)=2^2 by norm_num,log_pow] at l
  have one : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast at l
  nlinarith [show (1:ℝ) ≤ M by exact_mod_cast pm]

lemma countScale {H M N : ℕ} (pm : 0 < M) (hi : H ≤ 4^M) (n : N+1 ≤ (2+H)^2) :
    log (N+1:ℝ) ≤ 6*M ∧ (N:ℝ) ≤ exp (6*M) := by
  have l := log_le_log (by positivity : 0 < (N+1:ℝ))
    (by exact_mod_cast n : (N+1:ℝ) ≤ (2+H:ℝ)^2)
  rw [log_pow] at l
  push_cast at l
  have t : log (N+1:ℝ) ≤ 6*M := by linarith [logScale pm hi]
  exact ⟨t,by linarith [(log_le_iff_le_exp (by positivity)).mp t]⟩

lemma linearRoom {a b : ℝ} (p : 0 < b) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, a*M ≤ b*((M^2:ℕ):ℝ) := by
  obtain ⟨N,l⟩ := exists_nat_gt (a/b)
  refine ⟨N,?_⟩
  intro M hm
  have v := (div_lt_iff₀ p).mp (l.trans_le (by exact_mod_cast hm : (N:ℝ) ≤ M))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right v.le (Nat.cast_nonneg M)]

lemma uniformMargin {e D F : ℕ} {ρ c Z : ℝ}
    (margin : (e:ℝ)*(priceRate Z ρ+2)*(1-(F:ℝ)/D) < ρ*c) :
    ∃ k : ℝ, 1 ≤ k ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ H : ℕ, M^2 < H →
      ∀ h : ℝ, k*h ≤ H →
      (e:ℝ)*(priceRate Z ρ+2)*(1-(F:ℝ)/D)+e*(15*M/H)+e*h/H < ρ*c := by
  let δ := (ρ*c-e*(priceRate Z ρ+2)*(1-(F:ℝ)/D))/3
  have p : 0 < δ := by unfold δ; linarith
  let k := 1+e/δ
  have pk : 1 ≤ k := by unfold k; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨M₀,b⟩ := linearRoom (a:=e*15) p
  refine ⟨k,pk,M₀,?_⟩
  intro M hm H gh h big
  have low : ((M^2:ℕ):ℝ) < H := by exact_mod_cast gh
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  apply heightMargin hp (Nat.cast_nonneg _) (by linarith : 0 < k) big
  have l : (e:ℝ)*(15*M/H) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ hp,← mul_assoc]
    exact (b M hm).trans (mul_le_mul_of_nonneg_left low.le p.le)
  have v : (e:ℝ)/k ≤ δ := by
    rw [div_le_iff₀ (by linarith : 0 < k)]
    unfold k
    rw [mul_add,mul_div_cancel₀ _ p.ne']
    linarith
  unfold δ at *
  linarith
