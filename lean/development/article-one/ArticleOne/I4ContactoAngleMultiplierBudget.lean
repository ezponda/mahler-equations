import ArticleOne.I4ContactoAngleMultiplierWindow
import ArticleOne.I4ContactoAnglePhase
open Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem multiplierMassBudget {M d f B : ℕ} (pM : 2 ≤ M) (pd : 0 < d)
    (large : 13*(f+2)^f < M) :
    1/(M:ℝ)^(B+2*d*f+40) +
      4*((1/(2*(M:ℝ)^(2*d)*(1/(M:ℝ)^d)))^(2*(f+2))+
        4*(M:ℝ)^3*(1/(2*(M:ℝ)^(B+2*d*f+40)*(1/(M:ℝ)^B)))) <
      (((f+2:ℕ):ℝ)*(M:ℝ)^(2*d))⁻¹ ^ f := by
  let x := (M:ℝ)
  let a := 2*d*f
  have p : 0 < x := by unfold x; exact_mod_cast (show 0 < M by omega)
  have o : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ M by omega)
  have left : 1/x^(B+a+40) ≤ 1/x^(a+1) :=
    one_div_le_one_div_of_le (pow_pos p _) (pow_le_pow_right₀ o (by omega))
  have small : (1/(2*x^(2*d)*(1/x^d)))^(2*(f+2)) ≤ 1/x^(a+1) := by
    have eq : 2*x^(2*d)*(1/x^d) = 2*x^d := by
      rw [two_mul d,pow_add]
      field_simp [p.ne']
    rw [eq]
    have s := one_div_le_one_div_of_le (pow_pos p d) (show x^d ≤ 2*x^d by linarith [pow_pos p d])
    have u := pow_le_pow_left₀ (by positivity) s (2*(f+2))
    simp only [one_div_pow,← pow_mul] at u
    rw [one_div_pow]
    refine u.trans (one_div_le_one_div_of_le (pow_pos p _) (pow_le_pow_right₀ o ?_))
    unfold a
    rw [show d*(2*(f+2))=2*d*f+4*d by ring]
    omega
  have twist : 4*x^3*(1/(2*x^(B+a+40)*(1/x^B))) ≤ 2*(1/x^(a+1)) := by
    have e : 4*x^3*(1/(2*x^(B+a+40)*(1/x^B))) = 2*(1/x^(a+37)) := by
      rw [show B+a+40=B+(a+37)+3 by omega,pow_add,pow_add]
      field_simp [p.ne']
      <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (pow_pos p _) (pow_le_pow_right₀ o (by omega))) (by norm_num)
  have final : 13*(1/x^(a+1)) < ((f+2:ℝ)*x^(2*d))⁻¹ ^ f := by
    have fx : 0 < (f+2:ℝ)^f := by positivity
    have le : 13*(f+2:ℝ)^f < x := by
      unfold x
      exact_mod_cast large
    rw [inv_pow,mul_pow,← pow_mul,pow_succ]
    unfold a at *
    rw [← one_div ((f+2:ℝ)^f*x^(2*d*f))]
    apply (lt_div_iff₀ (mul_pos fx (pow_pos p _))).mpr
    have ex : 13*(1/(x^(2*d*f)*x))*((f+2:ℝ)^f*x^(2*d*f)) = 13*(f+2:ℝ)^f/x := by
      field_simp [p.ne']
    rw [ex]
    exact (div_lt_iff₀ p).mpr (by simpa using le)
  have all := (show 1/x^(B+a+40)+4*((1/(2*x^(2*d)*(1/x^d)))^(2*(f+2))+
      4*x^3*(1/(2*x^(B+a+40)*(1/x^B)))) ≤ 13*(1/x^(a+1)) by linarith only [left,small,twist]).trans_lt final
  simpa only [x,a,Nat.cast_add,Nat.cast_ofNat] using all

theorem multiplier {ι : Type} [Fintype ι] (R : ι → ℕ) {d B M : ℕ}
    (pd : 4 ≤ d) (pM : 2 ≤ M) (large : 13*(Fintype.card ι+2)^Fintype.card ι < M)
    (freq : Fintype.card ι+2 ≤ M^3) (θ : ℝ)
    (gap : signedNonresonance R (M^(2*d+3)) (1/(M:ℝ)^B) θ) :
    ∃ l : ℕ, 0 < l ∧ l ≤ M^(B+2*d*Fintype.card ι+40) ∧
      (∀ i, near ((l:ℝ)*θ) (R i) (1/(M:ℝ)^d)) ∧
      admissible (M^3) (1/(M:ℝ)^40) ((l:ℝ)*θ) := by
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have freq' : (Fintype.card ι+2)*M^(2*d) ≤ M^(2*d+3) := by
    rw [pow_add,mul_comm (M^(2*d))]
    exact Nat.mul_le_mul_right _ freq
  have twist : M^3*M^8 ≤ M^(2*d+3) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have room : 8*M^3 ≤ M^8 := by
    have h := Nat.pow_le_pow_left pM 5
    rw [show (8:ℕ)=5+3 by norm_num,pow_add]
    exact Nat.mul_le_mul_right _ (show 8 ≤ M^5 from (by norm_num : 8 ≤ 2^5).trans h)
  have nearBudget : 8*(M:ℝ)^8*(1/(M:ℝ)^40) ≤ 1 := by
    have h := Nat.pow_le_pow_left pM 32
    have q : (8:ℝ) ≤ (M:ℝ)^32 := by exact_mod_cast ((by decide : 8 ≤ 2^32).trans h)
    rw [show (40:ℕ)=32+8 by norm_num,pow_add,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right q (by positivity)
  have budget := multiplierMassBudget (d:=d) (B:=B) pM (by omega) large
  obtain ⟨l,hl,ln,near',far⟩ := multiplierWindow (m:=M^(2*d)) (r:=Fintype.card ι+2)
    (n:=M^(B+2*d*Fintype.card ι+40)) (k:=M^8) (H:=M^3) (C:=M^(2*d+3))
    (δ:=1/(M:ℝ)^B) (τ:=1/(M:ℝ)^d) (η:=1/(M:ℝ)^40) R θ
    (Nat.pow_pos (by omega)) (by omega) (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    (by positivity) (by positivity) freq' twist
    (by simpa only [Nat.cast_pow] using nearBudget) room gap (by
      push_cast
      simpa only [Nat.cast_add,Nat.cast_ofNat] using budget)
  refine ⟨l,hl,ln,fun i => ?_,fun h hh hn k => ?_⟩
  · have g := near' i
    rw [show (l:ℝ)*θ*R i = (R i:ℝ)*((l:ℝ)*θ) by ring] at g
    exact ⟨round _,g⟩
  have g := circleDistance_lt.mp (far h hh hn) k
  convert g using 2 <;> ring
