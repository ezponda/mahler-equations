import ArticleOne.I4ContactoAngleInitialArea
open Real MeasureTheory Set Finset Filter Topology
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem angleSupplyWithAbscissae {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    {κ B C Pstar L₀ L₁ : ℝ} (pκ : 0 < κ) (pB : 0 ≤ B) (pC : 1 ≤ C) (pP : 0 ≤ Pstar)
    (lossGap : L₀ < 19*κ) :
    ∃ Bwin > 0, ∀ᶠ M : ℝ in atTop,
      let Z := log M
      let H := ⌊exp (3*(C*Z))⌋₊
      let Y := M+Pstar*Z
      ∃ m : ℕ, Y ≤ m*log q ∧ m*log q ≤ Y+Bwin*Z^exponent ∧
        ∃ S : Finset ℕ, ⌈B*Z⌉₊ < S.card ∧ (∀ i ∈ S, (i:ℝ)*log p ≤ Bwin*Z^exponent) ∧ ∃ θ : ↥S → ℝ,
        (∀ i, admissible H (exp (-40*(C*Z))) (θ i)) ∧
        ∀ s : ℕ, ((∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧
          m*log q ≤ u*log p+v*log q+(L₀*Z+L₁)) ∨
          (∀ i ∈ S, p^i ∣ s)) →
        ∃ E : Finset ↥S, E.card ≤ 1 ∧ ∀ n : ℕ, s ∣ n →
          ∀ δ : ℝ, 0 ≤ δ → n ≤ δ*(q:ℝ)^m → ∀ i ∉ E, near (θ i) n δ := by
  obtain ⟨K,lam,eta₀,δ,k,pLam,lam1,pη,pδ,init⟩ :=
    initialFromAreaWithAbscissae cop hp hq pκ (show 0 ≤ B+1 by linarith) pC
  let Z := log
  let e := fun M : ℝ => δ*(Z M)^(-(1/beta))
  let W := fun M : ℝ => κ*Z M/e M
  let win := (K+lam+1)*(κ/δ)+log q
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have pwin : 0 < win := by unfold win;positivity
  refine ⟨win,pwin,?_⟩
  have Zbig : Tendsto Z atTop atTop := tendsto_log_atTop
  have eSmall : Tendsto e atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (div_pos one_pos betaPos)).comp Zbig).const_mul δ
    simpa only [e,mul_zero,Function.comp_apply] using this
  have expSmall (r : ℝ) : Tendsto (fun M => (Z M)^r/M) atTop (𝓝 0) := by
    have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r 1 one_pos).comp Zbig
    apply a.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with M h
    change (log M)^r*exp (-(1:ℝ)*log M) = (log M)^r/M
    rw [neg_mul,one_mul,exp_neg,exp_log h,div_eq_mul_inv]
  have power (M : ℝ) (z : 0 < Z M) : W M=κ/δ*(Z M)^exponent := widthPower z
  have tiny : Tendsto (fun M => ((lam+1)*W M+60*C*Z M)/M) atTop (𝓝 0) := by
    have a := (expSmall exponent).const_mul ((lam+1)*(κ/δ))
    have b : Tendsto (fun M => Z M/M) atTop (𝓝 0) := by simpa using expSmall 1
    have h := a.add (b.const_mul (60*C))
    apply (show Tendsto (fun M => (lam+1)*(κ/δ)*((Z M)^exponent/M)+60*C*(Z M/M)) atTop (𝓝 0)
      by simpa only [mul_zero,add_zero] using h).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with M h
    rw [power M (log_pos h)]
    ring
  have tall : Tendsto (fun M => (Z M)^(1/beta)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos one_pos betaPos)).comp Zbig
  have top₁ := Zbig.eventually (eventually_ge_atTop (max 1 (max (log p/κ) (max (log q/κ)
    (max ((log p+2*log q)/C) ((L₁+log q)/(19*κ-L₀)))))))
  filter_upwards [eventually_gt_atTop (1:ℝ),top₁,
    eSmall.eventually (gt_mem_nhds (lt_min zero_lt_one pη)),
    tiny.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    tall.eventually (eventually_ge_atTop ((60*C)/(lam*(κ/δ))))] with M pM zbig small mt atall
  have zm : 1 ≤ Z M := (le_max_left _ _).trans zbig
  have pz : 0 < Z M := by linarith
  have zp : log p ≤ κ*Z M := by
    exact mul_comm κ (Z M) ▸ (div_le_iff₀ pκ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans zbig))
  have zq : log q ≤ κ*Z M := by
    exact mul_comm κ (Z M) ▸ (div_le_iff₀ pκ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans zbig)))
  have Pz : log p+2*log q ≤ C*Z M := by
    have p : 0 < C := by linarith
    have h := (div_le_iff₀ p).mp ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans zbig))))
    linarith
  have lost : L₀*Z M+L₁+log q ≤ 19*(κ*Z M) := by
    have h := (div_le_iff₀ (sub_pos.mpr lossGap)).mp ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans zbig))))
    nlinarith
  have low : 60*(C*Z M) ≤ lam*W M := by
    have h := (div_le_iff₀ (by positivity : 0 < lam*(κ/δ))).mp atall
    have e : (Z M)^exponent=Z M*(Z M)^(1/beta) := by rw [exponent,rpow_add pz,rpow_one]
    rw [power M pz,e]
    nlinarith only [mul_le_mul_of_nonneg_right h pz.le]
  have high : 60*(C*Z M) ≤ M+Pstar*Z M-lam*W M-W M := by
    have e := (div_lt_iff₀ (by linarith : 0 < M)).mp mt
    nlinarith only [e,mul_nonneg pP pz.le]
  have ncap : (⌈B*Z M⌉₊:ℝ) ≤ (B+1)*Z M :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)
  obtain ⟨m,ml,mu,S,sn,x,angle⟩ := init zm zq zp Pz ncap (Nat.floor_le (by positivity))
    (small.trans_le (min_le_left _ _)).le (small.trans_le (min_le_right _ _)) low high lost
  have abscissa (i : ℕ) (hi : i ∈ S) : (i:ℝ)*log p ≤ win*(Z M)^exponent := by
    refine (x i hi).trans ?_
    have ez := power M pz
    change lam*W M+W M ≤ win*(Z M)^exponent
    rw [ez]
    unfold win
    have q : 0 ≤ (Z M)^exponent := by positivity
    have κδ : 0 ≤ κ/δ := by positivity
    nlinarith only [mul_nonneg (show 0 ≤ (K:ℝ)*(κ/δ) by positivity) q,mul_nonneg pq.le q]
  refine ⟨m,ml,mu.trans ?_,S,sn,abscissa,angle⟩
  have ex : 0 ≤ exponent := by unfold exponent;have h := betaPos;positivity
  have zpow : 1 ≤ (Z M)^exponent := one_le_rpow zm ex
  have e := power M pz
  -- The residual length is the rectangle width times a fixed constant.
  change M+Pstar*Z M+K*W M+lam*W M+W M+log q ≤ M+Pstar*Z M+win*(Z M)^exponent
  rw [e]
  unfold win
  nlinarith only [mul_le_mul_of_nonneg_left zpow pq.le]
theorem angleSupply {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    {κ B C Pstar L₀ L₁ : ℝ} (pκ : 0 < κ) (pB : 0 ≤ B) (pC : 1 ≤ C) (pP : 0 ≤ Pstar)
    (lossGap : L₀ < 19*κ) :
    ∃ Bwin > 0, ∀ᶠ M : ℝ in atTop,
      let Z := log M
      let H := ⌊exp (3*(C*Z))⌋₊
      let Y := M+Pstar*Z
      ∃ m : ℕ, Y ≤ m*log q ∧ m*log q ≤ Y+Bwin*Z^exponent ∧
        ∃ S : Finset ℕ, ⌈B*Z⌉₊ < S.card ∧ ∃ θ : ↥S → ℝ,
        (∀ i, admissible H (exp (-40*(C*Z))) (θ i)) ∧
        ∀ s : ℕ, ((∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧
          m*log q ≤ u*log p+v*log q+(L₀*Z+L₁)) ∨
          (∀ i ∈ S, p^i ∣ s)) →
        ∃ E : Finset ↥S, E.card ≤ 1 ∧ ∀ n : ℕ, s ∣ n →
          ∀ δ : ℝ, 0 ≤ δ → n ≤ δ*(q:ℝ)^m → ∀ i ∉ E, near (θ i) n δ := by
  obtain ⟨W,pW,h⟩ := angleSupplyWithAbscissae cop hp hq pκ pB pC pP lossGap
  refine ⟨W,pW,?_⟩
  filter_upwards [h] with M hM
  obtain ⟨m,l,r,S,c,_,θ,rest⟩ := hM
  exact ⟨m,l,r,S,c,θ,rest⟩
