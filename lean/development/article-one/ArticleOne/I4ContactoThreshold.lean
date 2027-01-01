import ArticleOne.I4ContactoError
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section

lemma centresCount {H : ℕ} (E : List ℤ) (ran : ∀ i ∈ E, 0 ≤ i ∧ i ≤ H) (nd : E.Nodup) :
    E.length ≤ H+1 := by
  have sub : E.toFinset ⊆ Icc (0:ℤ) H := by
    intro i hi
    exact mem_Icc.mpr (ran _ (List.mem_toFinset.mp hi))
  have l := card_le_card sub
  rw [List.toFinset_card_of_nodup nd,Int.card_Icc] at l
  omega

lemma scaleHigh {J M H : ℕ} (h : 2*(J+1) ≤ H) (top : H ≤ 4^M) :
    J*H < 2^(4*M+1) := by
  have v := Nat.mul_le_mul (show J ≤ 4^M by omega) top
  rw [← pow_two,show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,
    show 2*(M*2) = 4*M by ring] at v
  rw [pow_succ]
  have z : 0 < 2^(4*M) := by positivity
  omega

lemma cofactorCost {m : ℕ} {Y : ℝ} (p : 0 ≤ Y) (Z ρ : ℝ) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, (m:ℝ)*(priceB Z ρ H*Y) ≤ exp ((priceRate Z ρ+3)*H)/2 := by
  obtain ⟨H₀,h⟩ := exists_nat_gt (2*m*Y)
  refine ⟨H₀,?_⟩
  intro H l
  have b : 2*m*Y ≤ exp H := by
    have := h.trans_le (by exact_mod_cast l : (H₀:ℝ) ≤ H)
    linarith [add_one_le_exp (H:ℝ)]
  have w := Nat.floor_le (exp_pos ((priceRate Z ρ+2)*H)).le
  unfold priceB
  rw [show (priceRate Z ρ+3)*H = (priceRate Z ρ+2)*H+H by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 2*m*Y),
    mul_le_mul_of_nonneg_left b (exp_pos ((priceRate Z ρ+2)*H)).le]

lemma eventualCap (C : ℝ) : ∃ M₀ : ℕ, ∀ M ≥ M₀, C ≤ exp M := by
  obtain ⟨N,h⟩ := exists_nat_gt C
  refine ⟨N,?_⟩
  intro M hm
  linarith [show (N:ℝ) ≤ M by exact_mod_cast hm,add_one_le_exp (M:ℝ)]
