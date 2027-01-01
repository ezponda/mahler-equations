import Exact.Rectangles

/-! Adversarial controls in the actual coefficient field. -/
noncomputable section
namespace ArticleI
open Polynomial

def maskedFactor : K[X] := 1 - C 2 * X

def forbidden : Series := PowerSeries.X *
  (PowerSeries.mk fun n => (2 : K)^n)

theorem forbiddenEq : Represents forbidden X maskedFactor := by
  constructor
  · simp [maskedFactor]
  · have eq : (maskedFactor : Series) * (PowerSeries.mk fun n => (2:K)^n) = 1 := by
      rw [maskedFactor,coe_sub,coe_one,coe_mul,coe_C,coe_X,sub_mul,one_mul,mul_assoc,
        mul_comm PowerSeries.X,← pow_one PowerSeries.X]
      ext n
      rw [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_one]
      cases n with
      | zero => simp
      | succ n => simp [pow_succ',show 1 ≤ n+1 by omega]
    rw [forbidden,mul_left_comm,eq,mul_one,coe_X]

theorem forbiddenZero : PowerSeries.constantCoeff forbidden = 0 := by simp [forbidden]

theorem maskedPasses :
    Represents forbidden (X*maskedFactor) (maskedFactor^2) ∧
    ∀ w : ℂ, (maskedFactor^2).eval₂ embed w = 0 →
      (X*maskedFactor).eval₂ embed w ≠ 0 → ∃ m : ℕ, 0 < m ∧ w^m = 1 := by
  constructor
  · refine ⟨by simp [maskedFactor],?_⟩
    rw [pow_two,coe_mul,mul_assoc,forbiddenEq.2,coe_mul,mul_comm]
  · intro w hw hn
    rw [eval₂_pow] at hw
    exact (hn (by rw [eval₂_mul,eq_zero_of_pow_eq_zero hw,mul_zero])).elim

theorem forbiddenNoSum (y : ℂ) : ¬ HasSum (term forbidden (embed (1/2))) y := by
  intro s
  have e := specializationIdentity forbiddenEq s
  rw [maskedFactor,eval_sub,eval_one,eval_mul,eval_C,eval_X,show (1:K)-2*(1/2) = 0 by norm_num,map_zero,zero_mul] at e
  exact (by norm_num : (0:K) ≠ 1/2) (embed.injective ((map_zero embed).trans e))

theorem forbiddenAllFractions : ¬AllowedRHS forbidden := by
  intro h
  have cv := rhsConverges h (embed (1/2)) (by
    rw [map_div₀,map_one,map_ofNat,norm_div]; norm_num)
  exact forbiddenNoSum _ cv.of_norm.hasSum

theorem repeatedAllowed (k : ℕ) :
    ∃ R : Series, Represents R X ((1-X)^k) ∧ AllowedRHS R := by
  have cycl : Cyclotomic ((1-X)^k) := by
    intro w hw
    rw [eval₂_pow,eval₂_sub,eval₂_one,eval₂_X] at hw
    exact ⟨1,by decide,by rw [pow_one,← sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw)]⟩
  have h0 : ((1-X:K[X])^k).eval 0 ≠ 0 := by simp
  obtain ⟨B,hB,_⟩ := inverseConverges _ h0 cycl
  have rep : Represents (PowerSeries.X * B) X ((1-X)^k) :=
    ⟨h0,by rw [mul_left_comm,hB,mul_one,coe_X]⟩
  exact ⟨_,rep,by simp,_,_,rep,cycl⟩

def forcedCoeff (R : Series) (n : ℕ) : K :=
  PowerSeries.coeff n R +
    if 0 < n ∧ 2 ∣ n then forcedCoeff R (n/2) else 0
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

theorem forcedExists (R : Series) (hr : PowerSeries.constantCoeff R = 0) :
    ∃ f : Series, PowerSeries.constantCoeff f = 0 ∧ f - V 2 f = R := by
  have h0 : forcedCoeff R 0 = 0 := by
    rw [forcedCoeff]; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,hr]
  refine ⟨PowerSeries.mk (forcedCoeff R),?_,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,h0]
  · ext n
    simp only [map_sub,V,PowerSeries.coeff_mk]
    by_cases hz : n = 0
    · simp [hz,h0,PowerSeries.coeff_zero_eq_constantCoeff_apply,hr]
    · rw [forcedCoeff]
      simp [Nat.pos_of_ne_zero hz]

theorem forcedDiverges {f : Series} (e : f - V 2 f = forbidden) :
    ¬Summable (term f (1/2)) := by
  intro s
  have t : Summable (fun n => ‖term f ((1/2)^2) n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ s.norm
    intro n
    rw [term,term,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_of_le_one (norm_nonneg _) (by norm_num) (by decide)) _) (norm_nonneg _)
  have vs := (Vsum (by decide : 0 < 2)).mpr t.of_norm.hasSum
  have eq : term forbidden (embed (1/2)) = term f (1/2) - term (V 2 f) (1/2) := by
    funext n
    simp only [← e,term,map_div₀,map_one,map_ofNat,map_sub,sub_mul,Pi.sub_apply]
  apply forbiddenNoSum _
  rw [eq]
  exact s.hasSum.sub vs

theorem falseZero :
    ∃ f : Series, PowerSeries.constantCoeff f = 0 ∧ f - V 2 f = forbidden ∧
      ¬Summable (term f (1/2)) ∧ ∑' n, term f (1/2) n = 0 := by
  obtain ⟨f,h,e⟩ := forcedExists _ forbiddenZero
  exact ⟨f,h,e,forcedDiverges e,tsum_eq_zero_of_not_summable (forcedDiverges e)⟩

theorem nonunitImpossible (f : Series) :
    V 2 f + V 3 f ≠ V 2 PowerSeries.X := by
  intro e
  have h := congrArg (PowerSeries.coeff 2) e
  have k := congrArg (PowerSeries.coeff 3) e
  norm_num [V,PowerSeries.coeff_X] at h k
  exact one_ne_zero (h.symm.trans k)
end ArticleI
