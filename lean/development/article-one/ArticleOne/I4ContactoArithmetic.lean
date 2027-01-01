import ArticleOne.I4ContactoMeasure
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section

lemma heightMargin {H h e K₁ c ρ C D F ε : ℝ} (ph : 0 < H) (pe : 0 ≤ e)
    (pk : 0 < K₁) (big : K₁*h ≤ H)
    (slack : e*ε + e/K₁ < ρ*c-e*(C+2)*(1-F/D)) :
    e*(C+2)*(1-F/D)+e*ε+e*h/H < ρ*c := by
  have t : e*h/H ≤ e/K₁ := by
    rw [div_le_div_iff₀ ph pk]
    linear_combination e*big
  linarith

lemma polyLoss {H j : ℕ} {r k B err : ℝ} (pk : 0 ≤ k)
    (large : k ≤ r/2*(2+H)) (cost : k*log (2+H) ≤ err) :
    (2+(H:ℝ)+j)^k * exp B ≤ exp (B+err+r/2*j) := by
  have h : (0:ℝ) < 2+H := by positivity
  have a := log_le_sub_one_of_pos (show (0:ℝ)<(2+(H:ℝ)+j)/(2+H) by positivity)
  rw [log_div (by positivity) h.ne'] at a
  have l : log (2+(H:ℝ)+j)-log (2+H) ≤ j/(2+H:ℝ) := by
    exact a.trans (by field_simp; linarith)
  have z : k/(2+H) ≤ r/2 := (div_le_iff₀ h).mpr large
  rw [Real.rpow_def_of_pos (by positivity),← exp_add,exp_le_exp]
  have v := mul_le_mul_of_nonneg_left l pk
  rw [← mul_div_assoc,mul_comm k (j:ℝ)] at v
  have t := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg j)
  rw [← mul_div_assoc] at t
  linarith

variable {F : Type*} [NormedField F] {H G : ℕ}
structure NormData (p : LocalCosts H G) (c : F) where
  D : F
  M : ℕ
  pos : 0 < M
  n : ℕ
  degree : (n:ℝ) = p.e-p.η
  conjugates : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ conjugates i
  overhead : ℝ
  denom : ℝ
  house : ∀ i, conjugates i ≤ exp (p.ρ*G+overhead)
  budget : denom+n*overhead ≤ p.err
  arch : p.η = 1 → (M:ℝ) = ‖D*c‖*∏ i, conjugates i ∧ ‖D‖ ≤ exp denom
  finite : p.η = 0 → (M:ℝ) = ∏ i, conjugates i ∧ ‖D‖ ≤ exp denom ∧
    ‖(M:F)‖ ≤ ‖D*c‖ ∧ (M:ℝ)⁻¹ ≤ ‖(M:F)‖

theorem normLead (p : LocalCosts H G) (c : F) (a : NormData p c) :
    exp (-((p.e-p.η)*p.ρ*G+p.err)) ≤ ‖c‖ := by
  let Z := ∏ i, a.conjugates i
  have pm := a.pos
  have floor : (1:ℝ) ≤ a.M := by exact_mod_cast pm
  have b : Z ≤ exp (a.n*(p.ρ*G+a.overhead)) := by
    rw [exp_nat_mul]
    simpa using (Finset.prod_le_prod₀ (s := univ) (fun i _ => a.nonneg i) (fun i _ => a.house i))
  have h : 1 ≤ ‖a.D*c‖*Z ∧ ‖a.D‖ ≤ exp a.denom := by
    rcases p.place with m|m
    · obtain ⟨eq,d,v,l⟩ := a.finite m
      refine ⟨?_,d⟩
      change (a.M:ℝ) = Z at eq
      rw [← eq,← div_le_iff₀ (by positivity : (0:ℝ)<a.M),one_div]
      exact l.trans v
    obtain ⟨eq,d⟩ := a.arch m
    exact ⟨floor.trans_eq eq,d⟩
  have e := h.1.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  rw [norm_mul,mul_comm ‖a.D‖,mul_assoc] at e
  have l := e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.2 (exp_pos _).le) (norm_nonneg _))
  rw [← exp_add] at l
  apply le_trans _ ((div_le_iff₀ (exp_pos _)).mpr l)
  rw [one_div,← exp_neg,exp_le_exp,← a.degree]
  linarith [a.budget]
