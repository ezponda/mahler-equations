import ArticleOne.I4ContactoAngleAreaNormalize
import ArticleOne.I4ContactoScale
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

lemma betaLtOne : beta < 1 := by
  have p := log_pos (by norm_num : (1:ℝ) < 2)
  unfold beta
  have e : log 3 < 2*log 2 := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← log_pow]
    exact log_lt_log (by norm_num) (by norm_num)
  exact sub_lt_iff_lt_add.mpr ((div_lt_iff₀ p).mpr (by linarith))

/-- The area estimate of R4 gives the strict threshold used by the cell count. -/
theorem areaToCount {K lam κ N c q : ℝ} (pK : 0 < K) (l : 0 ≤ lam)
    (pk : 0 < κ) (pN : 0 ≤ N) (pc : 0 < c) (pq : 0 ≤ q) :
    ∃ δ > 0, ∀ {Z : ℝ} {n : ℕ}, 1 ≤ Z → q ≤ κ*Z → n ≤ N*Z →
      let eta := δ*Z^(-(1/beta))
      let t := κ*Z
      let W := t/eta
      let D := K*W
      let a := lam*W
      (D+a+W+2*q)*20*n*t + (D+4*W)*t < c*W*D*eta^(1-beta) := by
  let B := (K+lam+3)*20*N+K+4
  have pB : 0 < B := by unfold B; positivity
  let u := (B+1+c*K)/(c*K)
  have pu : 0 < u := by unfold u;positivity
  let δ := u^(-(1/beta))
  have pδ : 0 < δ := rpow_pos_of_pos pu _
  have eδ : δ^(-beta)=u := by
    unfold δ
    rw [← rpow_mul pu.le,show -(1/beta)*(-beta)=1 by field_simp [betaPos.ne'],rpow_one]
  refine ⟨δ,pδ,?_⟩
  intro Z n pZ qt cap eta t W D a
  have z : 0 < Z := by linarith
  have pE : 0 < eta := mul_pos pδ (rpow_pos_of_pos z _)
  have pt : 0 < t := mul_pos pk z
  have pW : 0 < W := div_pos pt pE
  have qW : q ≤ W := by
    by_cases h : eta ≤ 1
    · exact qt.trans (le_div_self pt.le pE h)
    have h' : eta^(-beta) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [betaPos])
    have e : eta^(-beta)=u*Z := by change (δ*Z^(-(1/beta)))^(-beta)=_; rw [bandPower z pδ,eδ]
    rw [e] at h'
    have un : 1 ≤ u := by
      unfold u
      rw [le_div_iff₀ (mul_pos pc pK)]
      linarith
    have rr : 1 ≤ eta^(-beta) := by rw [e];exact one_le_mul_of_one_le_of_one_le un pZ
    exact False.elim ((rpow_lt_one_of_one_lt_of_neg (lt_of_not_ge h) (by linarith [betaPos])).not_ge rr)
  have eq : c*W*D*eta^(1-beta) = (B+1+c*K)*Z*W*t := by
    change c*W*(K*W)*eta^(1-beta) = _
    have a₀ : W*eta=t := div_mul_cancel₀ _ pE.ne'
    have a₁ : eta^(1-beta)=eta*eta^(-beta) := by rw [sub_eq_add_neg,rpow_add pE,rpow_one]
    have a₂ : eta^(-beta)=u*Z := by change (δ*Z^(-(1/beta)))^(-beta)=_; rw [bandPower z pδ,eδ]
    have a₃ : c*K*u=B+1+c*K := by unfold u;field_simp
    rw [a₁,a₂]
    calc
      _ = (c*K*u)*Z*W*(W*eta) := by ring
      _ = _ := by rw [a₃,a₀]
  rw [eq]
  have two : (D+a+W+2*q)*20*n*t ≤ ((K+lam+3)*20*N)*Z*W*t := by
    have p : 0 ≤ D+a+W+2*q := by dsimp [D,a];positivity
    have a₀ : D+a+W+2*q ≤ (K+lam+3)*W := by dsimp [D,a];nlinarith
    have e := mul_le_mul a₀ cap (Nat.cast_nonneg _) (by positivity)
    have h := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 20*t)
    nlinarith only [h]
  have edges : (D+4*W)*t ≤ (K+4)*Z*W*t := by
    have e : (D+4*W)*t=(K+4)*(W*t) := by dsimp [D];ring
    rw [e]
    have h := mul_le_mul_of_nonneg_right pZ (by positivity : 0 ≤ (K+4)*(W*t))
    nlinarith only [h]
  have margin : 0 < Z*W*t := by positivity
  unfold B
  nlinarith only [two,edges,margin,mul_nonneg (mul_pos pc pK).le margin.le]
