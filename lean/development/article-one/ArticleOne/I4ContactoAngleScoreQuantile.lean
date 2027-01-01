import ArticleOne.I4ContactoAngleScoreChernoff
import ArticleOne.I4ContactoAngleFaceAvailable
import Mathlib.Analysis.Complex.ExponentialBounds
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem binomialTail_anti (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    binomialTail n j ≤ binomialTail n i :=
  sum_le_sum_of_subset_of_nonneg (fun _ hx => mem_Icc.mpr
    ⟨h.trans (mem_Icc.mp hx).1,(mem_Icc.mp hx).2⟩) (fun k _ _ => binomialMass_nonneg n k)

theorem scoreQuantileRoom {n k d : ℕ} (pd : 0 < d)
    (large : 10^9*(d:ℝ)^2 ≤ n)
    (cap : (k:ℝ) ≤ (n:ℝ)/2+(n:ℝ)/(20000*(d:ℝ))+1) :
    k+d+200*d ≤ n ∧ ∀ j < k+d+200*d,
      (1-1/(1000*(d:ℝ)))*binomialMass n j ≤ binomialMass n (j+1) := by
  have P : (0:ℝ) < d := Nat.cast_pos.mpr pd
  have D : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from pd)
  have dn : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  have sq : 0 ≤ (d:ℝ)^2 := sq_nonneg _
  have n0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have w : (n:ℝ)/(20000*(d:ℝ)) ≤ n/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have e := mul_nonneg n0 (sub_nonneg.mpr (show (4:ℝ) ≤ 20000*d by linarith))
    nlinarith only [e]
  have ample : (402:ℝ)*d+3 ≤ (n:ℝ)/(10000*(d:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [large,dn,sq]
  have ncap : k+d+200*d ≤ n := by
    exact_mod_cast (show (k:ℝ)+d+200*d ≤ n by nlinarith only [cap,w,large,dn,D])
  refine ⟨ncap,fun j hj => binomialMass_compare (by omega) ?_⟩
  have jn : j ≤ n := by omega
  rw [Nat.cast_sub jn]
  have J : (j:ℝ) ≤ k+d+200*d := by exact_mod_cast hj.le
  have e : (1-1/(1000*(d:ℝ)))*((j:ℝ)+1) =
      (j:ℝ)+1-((j:ℝ)+1)/(1000*(d:ℝ)) := by ring
  rw [e]
  by_cases near : (n:ℝ)/2 ≤ (j:ℝ)+1
  · have g : (n:ℝ)/(20000*(d:ℝ)) = ((n:ℝ)/(10000*(d:ℝ)))/2 := by
      field_simp [P.ne']
      <;> ring
    have left : 2*(j:ℝ)+1-n ≤ 2*((n:ℝ)/(10000*(d:ℝ))) := by linarith only [cap,J,ample,g]
    have right : 2*((n:ℝ)/(10000*(d:ℝ))) ≤ ((j:ℝ)+1)/(1000*(d:ℝ)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right near P.le,n0,P.le,mul_nonneg n0 P.le]
    linarith only [left.trans right]
  · have nn : 0 ≤ ((j:ℝ)+1)/(1000*(d:ℝ)) := by positivity
    linarith

theorem scoreQuantile {M d : ℕ} (pM : 2 ≤ M) (pd : 0 < d) :
    let n := scoreCount M d
    ∃ k : ℕ, d+1 ≤ k ∧ (9/(80*(M:ℝ)^2)) ≤ binomialTail n (k+d) ∧
      binomialTail n (k-d) ≤ 11/(80*(M:ℝ)^2) := by
  intro n
  let G := (M:ℝ)^2
  let p := 1/(8*G)
  let u : ℝ := 1/(10000*(d:ℝ))
  let k₀ := ⌈(n:ℝ)/2+(n:ℝ)/(20000*(d:ℝ))⌉₊
  have pG : 4 ≤ G := by
    unfold G
    have v : (2:ℝ) ≤ M := by exact_mod_cast pM
    nlinarith
  have l4 : (1:ℝ) < log 4 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  have lG := l4.le.trans (log_le_log (by norm_num) pG)
  have pn : (10^10:ℝ)*(d:ℝ)^2*log G ≤ n := Nat.le_ceil _
  have large : 10^9*(d:ℝ)^2 ≤ n := by
    nlinarith only [pn,mul_le_mul_of_nonneg_left lG
      (show 0 ≤ (10^10:ℝ)*(d:ℝ)^2 by positivity),sq_nonneg (d:ℝ)]
  have dt : 0 < (d:ℝ) := Nat.cast_pos.mpr pd
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from pd)
  have dn : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  have k₀ce : (n:ℝ)/2+(n:ℝ)/(20000*(d:ℝ)) ≤ k₀ := Nat.le_ceil _
  have cap₀ : (k₀:ℝ) ≤ (n:ℝ)/2+(n:ℝ)/(20000*(d:ℝ))+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h₀ : binomialTail n k₀ ≤ p := by
    refine (binomialChernoff n k₀ (u:=u) (by unfold u;positivity)).trans ?_
    have l : (n:ℝ)*u^2/2-u*(2*(k₀:ℝ)-n) ≤ -(50*log G) := by
      have g : (n:ℝ)*u^2/2-u*(2*(k₀:ℝ)-n) ≤ -(n:ℝ)/(200000000*(d:ℝ)^2) := by
        have rel := mul_le_mul_of_nonneg_left k₀ce (show 0 ≤ 2*u by unfold u;positivity)
        unfold u at rel ⊢
        field_simp [dt.ne'] at rel ⊢
        nlinarith only [rel]
      have h := div_le_div_of_nonneg_right pn (show 0 ≤ 200000000*(d:ℝ)^2 by positivity)
      have ex : (10^10*(d:ℝ)^2*log G)/(200000000*(d:ℝ)^2) = 50*log G := by
        field_simp [dt.ne']
        <;> ring
      rw [ex] at h
      rw [neg_div] at g
      linarith only [g,h]
    have le : log (8*G) ≤ 50*log G := by
      rw [log_mul (by norm_num) (by positivity),show (8:ℝ)=2^3 by norm_num,log_pow]
      norm_num
      linarith [log_two_lt_d9]
    refine exp_le_exp.mpr (l.trans (neg_le_neg le)) |>.trans_eq ?_
    rw [exp_neg,exp_log (by positivity)]
    simp [p]
  let ok (k : ℕ) := binomialTail n k ≤ p
  have ex : ∃ k, ok k := ⟨k₀,h₀⟩
  let k := Nat.find ex
  have q : ok k := Nat.find_spec ex
  have k_le : k ≤ k₀ := Nat.find_min' ex h₀
  have below : d+1 ≤ k := by
    by_contra! h
    have hd : 2*d ≤ n := by
      exact_mod_cast (show (2:ℝ)*d ≤ n by nlinarith only [large,dn,dt])
    have leap := (binomialMedianLower hd).trans
      ((binomialTail_anti n (show k ≤ d by omega)).trans q)
    have den : (0:ℝ) < 8*G := by positivity
    unfold p at leap
    rw [le_div_iff₀ den] at leap
    linarith
  have prev : p < binomialTail n (k-1) := lt_of_not_ge (Nat.find_min ex (by omega))
  have cap : (k:ℝ) ≤ (n:ℝ)/2+(n:ℝ)/(20000*(d:ℝ))+1 := (Nat.cast_le.mpr k_le).trans cap₀
  obtain ⟨fit,rat⟩ := scoreQuantileRoom pd large cap
  have pp : 0 < p := by unfold p;positivity
  have ⟨hi,lo⟩ := binomialQuantileComparison pd pp below fit q prev
    (fun j _ hj => rat j hj)
  refine ⟨k,below,?_,?_⟩
  · have ei : (9/10:ℝ)*p = 9/(80*(M:ℝ)^2) := by
      unfold p G
      ring
    exact ei.symm.trans_le hi
  · have ei : (11/10:ℝ)*p = 11/(80*(M:ℝ)^2) := by
      unfold p G
      ring
    exact lo.trans_eq ei
