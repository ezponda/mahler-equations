import ArticleOne.I4ContactoAnglePackingEstimate
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def packingConstant (g : ℝ) :=
  let q := (1-(2:ℝ)^(-(1-g)))⁻¹
  (1+1536*q) + thinConstant g*80*(2:ℝ)^(1-g)*q +
    thinConstant g*80*(2+q)/(log 2) + 384*q*482/(log 2)

theorem packingNormalize {ι : Type} {lam eta y W g : ℝ} {K : ℕ} (pK : 0 < K) (pW : 0 < W)
    (pl : 0 < lam) (lW : lam ≤ 1) (pe : 0 < eta) (eW : eta ≤ 1)
    (pg : 0 < g) (hg : g < 1) (entropy : (2:ℝ)^(2-g)=3)
    (u : Finset ι) (a b l : ι → ℝ)
    (retained : ∀ i ∈ u, eta*W ≤ l i)
    (bounds : ∀ i ∈ u, lam*W ≤ a i ∧ a i ≤ lam*W+W ∧ y ≤ b i ∧ b i ≤ y+K*W ∧ 0 ≤ a i-l i)
    (dis : (u : Set ι).PairwiseDisjoint fun i => triXY (a i) (b i) (l i)) :
    let A := (area (complement (lam*W) y W (K*W) u a b l)).toReal
    (K:ℝ)^(1-g) ≤ packingConstant g *
      (A/(W^2*eta^g)+1+K*lam^(1-g)*log (2/lam)+K*eta^(1-g)*log (4/eta)) := by
  let β := 1-g
  let q := (1-(2:ℝ)^(-β))⁻¹
  let T := thinConstant g
  let x := lam*W
  let t := eta*W
  let A := (area (complement x y W (K*W) u a b l)).toReal
  let m := A/(W^2*eta^g)
  have pK' : (1:ℝ) ≤ K := by exact_mod_cast pK
  have pq : 0 < q := inv_pos.mpr (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by dsimp [β];linarith)))
  have pT : 0 < T := thinConstantPos hg
  have pm : 0 ≤ m := by unfold m;positivity
  have lg : 0 < log 2 := log_pos (by norm_num)
  have pt : 0 < t := mul_pos pe pW
  have px : 0 < x := mul_pos pl pW
  have H := packingEstimate pK pW px (mul_le_of_le_one_left pW.le lW)
    pt (mul_le_of_le_one_left pW.le eW) pg hg entropy u a b l retained bounds dis
  have eqX : (2*W)/x=2/lam := by unfold x;field_simp
  have eqt : (2*W)/t=2/eta := by unfold t;field_simp
  have eL : (legBin (2*W) x:ℝ) ≤ log (2/lam)/log 2 := by
    unfold legBin
    rw [eqX]
    exact Nat.floor_le (div_nonneg (log_nonneg ((le_div_iff₀ pl).mpr (by linarith))) lg.le)
  have eT : (legBin (2*W) t:ℝ) ≤ log (4/eta)/log 2 := by
    unfold legBin
    rw [eqt]
    exact (Nat.floor_le (div_nonneg (log_nonneg ((le_div_iff₀ pe).mpr (by linarith))) lg.le)).trans
      (div_le_div_of_nonneg_right (log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) pe.le)) lg.le)
  have lL : log 2 ≤ log (2/lam) := log_le_log (by norm_num) ((le_div_iff₀ pl).mpr (by linarith))
  have lT : log 2 ≤ log (4/eta) := log_le_log (by norm_num) ((le_div_iff₀ pe).mpr (by linarith))
  have rL : 1 ≤ log (2/lam)/log 2 := (le_div_iff₀ lg).mpr (by simpa using lL)
  have rT : 1 ≤ log (4/eta)/log 2 := (le_div_iff₀ lg).mpr (by simpa using lT)
  have normW : W*W^β = W^(2-g) := by
    conv_lhs => arg 1; rw [← rpow_one W]
    rw [← rpow_add pW,show 1+β=2-g by unfold β;ring]
  have areaEq : A*t^(-g) = m*W^(2-g) := by
    unfold t m
    rw [mul_rpow pe.le pW.le,rpow_neg pe.le,← normW,← rpow_two]
    have w : W^β=W*W^(-g) := by
      rw [show β=1+(-g) by unfold β;ring,rpow_add pW,rpow_one]
    rw [w,rpow_two]
    field_simp [pW.ne',(rpow_pos_of_pos pe g).ne']
  have shift : t^β*(A/t)=A*t^(-g) := by
    rw [← mul_div_assoc,mul_comm (t^β) A,mul_div_assoc,
      show t^β/t=t^β/t^(1:ℝ) from by simp,← rpow_sub pt,
      show β-1= -g by unfold β;ring]
  change (K:ℝ)^β*W^(2-g) ≤ A*t^(-g) +
    384*t^β*q*(4*A/t+W+(K:ℝ)*W+16*((K:ℝ)*W+9*W)*(legBin (2*W) t+2)) +
    T*(16*((K:ℝ)*W+4*W)*x^β*(legBin (2*W) x+1+q)+80*W*(2*W)^β*q) at H
  have ht : t^β=eta^β*W^β := mul_rpow pe.le pW.le
  have hx : x^β=lam^β*W^β := mul_rpow pl.le pW.le
  have h2 : (2*W)^β=2^β*W^β := mul_rpow (by norm_num) pW.le
  have mid :
      (K:ℝ)^β ≤
        (1+1536*q)*m + T*80*(2:ℝ)^β*q +
        T*16*(K+4)*lam^β*(legBin (2*W) x+1+q) +
        384*q*eta^β*(1+K+16*(K+9)*(legBin (2*W) t+2)) := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos pW (2-g))
    have e : 384*t^β*q*(4*A/t+W+K*W+16*(K*W+9*W)*(legBin (2*W) t+2)) =
        1536*q*(A*t^(-g))+(384*q*eta^β*(1+K+16*(K+9)*(legBin (2*W) t+2)))*W^(2-g) := by
      rw [← normW,← shift]
      linear_combination
        (384*q*(W+K*W+16*(K*W+9*W)*(legBin (2*W) t+2)))*ht
    rw [e,areaEq,hx,h2] at H
    rw [← normW] at H ⊢
    convert H using 1 <;> ring
  have a₀ : (K:ℝ)+4 ≤ 5*K := by linarith
  have a₁ : (K:ℝ)+9 ≤ 10*K := by linarith
  have a₂ : (legBin (2*W) x:ℝ)+1+q ≤ (2+q)*(log (2/lam)/log 2) := by
    nlinarith only [eL,mul_le_mul_of_nonneg_left rL (show 0 ≤ 1+q by positivity)]
  have a₃ : (legBin (2*W) t:ℝ)+2 ≤ 3*(log (4/eta)/log 2) := by linarith
  have a₄ : (1:ℝ)+K+16*(K+9)*(legBin (2*W) t+2) ≤ 482*K*(log (4/eta)/log 2) := by
    have e := mul_le_mul a₁ a₃ (by positivity) (by positivity)
    have r := mul_le_mul_of_nonneg_left rT (show 0 ≤ (2:ℝ)*K by positivity)
    nlinarith only [e,r,pK']
  have bl : T*16*(K+4)*lam^β*(legBin (2*W) x+1+q) ≤
      (T*80*(2+q)/log 2)*(K*lam^β*log (2/lam)) := by
    have e := mul_le_mul a₀ a₂ (by positivity) (by positivity)
    have f := mul_le_mul_of_nonneg_right e (show 0 ≤ T*16*lam^β by positivity)
    calc
      _ = ((K+4)*(legBin (2*W) x+1+q))*(T*16*lam^β) := by ring
      _ ≤ _ := f.trans_eq (by ring)
  have bt : 384*q*eta^β*(1+K+16*(K+9)*(legBin (2*W) t+2)) ≤
      (384*q*482/log 2)*(K*eta^β*log (4/eta)) :=
    (mul_le_mul_of_nonneg_left a₄ (by positivity)).trans_eq (by ring)
  refine mid.trans ?_
  unfold packingConstant
  change _ ≤ ((1+1536*q)+T*80*(2:ℝ)^β*q+T*80*(2+q)/log 2+384*q*482/log 2) *
    (m+1+K*lam^β*log (2/lam)+K*eta^β*log (4/eta))
  have l : 0 ≤ (K:ℝ)*lam^β*log (2/lam) := mul_nonneg (by positivity) (lg.le.trans lL)
  have t : 0 ≤ (K:ℝ)*eta^β*log (4/eta) := mul_nonneg (by positivity) (lg.le.trans lT)
  nlinarith only [bl,bt,l,t,pm,pq,pT,
    mul_nonneg (show 0 ≤ 1+1536*q by positivity) (show 0 ≤ 1+(K:ℝ)*lam^β*log (2/lam)+K*eta^β*log (4/eta) by positivity),
    mul_nonneg (show 0 ≤ T*80*(2:ℝ)^β*q by positivity) (show 0 ≤ m+(K:ℝ)*lam^β*log (2/lam)+K*eta^β*log (4/eta) by positivity),
    mul_nonneg (show 0 ≤ T*80*(2+q)/log 2 by positivity) (show 0 ≤ m+1+(K:ℝ)*eta^β*log (4/eta) by positivity),
    mul_nonneg (show 0 ≤ 384*q*482/log 2 by positivity) (show 0 ≤ m+1+(K:ℝ)*lam^β*log (2/lam) by positivity)]
