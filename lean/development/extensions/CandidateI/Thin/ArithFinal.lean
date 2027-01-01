import ArticleOne.I4ContactoTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The final comparison of Lemma `thintransfer` (Article I-R9)

Printed (thin.tex, proof of Lemma `thintransfer`, "Lower bound for β" and "The tail and the
conclusion"). At the place `v` (any normed field `F` receiving `E`):

* `δ_U = α^{n_0 - k_*} β` with `n_0 ≤ k_*` and `|α|_v < 1`, so `|δ_U|_v ≥ |β|_v`
  (`delta_lower`);
* `β_* = Q_U a_α^{g'} β` is a nonzero algebraic integer with `log^+` of its house `≤ L`, so the
  product formula gives `|β_*|_v ≥ e^{-eL}` (hypothesis `hstar`); with `L ≤ ρG + g'c_α + KM`,
  `log(Q_U a_α^{g'}) ≤ K'M + g'c_α`, `g' ≤ ηG/50 + 1` and `C_α = (e+1)c_α/50` this gives
  `log|δ_U|_v ≥ -(eρ + C_α η)G - K_1 M` (`delta_from_beta`);
* Lemma `gaplemma`(1) gives `U(α) = α^{k_*}(δ_U + t)` with
  `log|t|_v ≤ -λG + ρG + K_2 M` (hypotheses `hU`, `htail`);
* `(e+1)ρ + C_α η < λ/2` makes the first coefficient dominate for large `H` (with
  `M = log H`, `M^2 - 1 ≤ G ≤ M^2`), and `QU(α) = R_0(ξ)V(ξ)`, `|Q|_v ≥ e^{-CH}`,
  `|V(ξ)|_v ≤ e^{K_3 H}`, `k_* ≤ (J+1)H` give `|R_0(ξ)|_v ≥ e^{-C_2 H}` (`final_compare`).

The threshold `H_0` and the constant `C_2` depend only on `e, ρ, η, C_α, λ, C, J, K_1, K_2,
K_3` (resp. `K, K', c_α`), chosen before `R_0`: they are produced before the data of the scale
and of `R_0` are quantified (`∃ H₀ C₂, ∀ H ≥ H₀, ∀ ...`).
-/

set_option autoImplicit false
open Real

namespace CandidateI.Thin.Arith

variable {F : Type*} [NormedField F]

/-- `δ_U α^{k_* - n_0} = β` and `|α|_v ≤ 1` give `|β|_v ≤ |δ_U|_v`. -/
theorem delta_lower {a β δ : F} {n0 kstar : ℕ} (ha : ‖a‖ ≤ 1)
    (hδ : δ * a ^ (kstar - n0) = β) : ‖β‖ ≤ ‖δ‖ := by
  rw [← hδ, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)

/-- **Lower bound for `β`** (printed): `log|δ_U|_v ≥ -(eρ + C_α η) G - K_1 M` with
`K_1 = eK + K' + (e+1) c_α`, for `M ≥ 1`. -/
theorem delta_from_beta {a β βstar δ : F} {n0 kstar N : ℕ} (hN0 : 0 < N)
    {e ρ η cα Cα G M L K K' g' : ℝ} (he : 0 ≤ e) (hcα : 0 ≤ cα) (hM : 1 ≤ M)
    (hCα : Cα = (e + 1) * cα / 50)
    (ha : ‖a‖ ≤ 1) (hδ : δ * a ^ (kstar - n0) = β) (hβ : βstar = (N : F) * β)
    (hstar : exp (-(e * L)) ≤ ‖βstar‖)
    (hL : L ≤ ρ * G + g' * cα + K * M) (hNlog : Real.log N ≤ K' * M + g' * cα)
    (hg : g' ≤ η * G / 50 + 1) :
    exp (-((e * ρ + Cα * η) * G + (e * K + K' + (e + 1) * cα) * M)) ≤ ‖δ‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNn : ‖(N : F)‖ ≤ N := by
    have h := Nat.norm_cast_le (α := F) N
    rwa [norm_one, mul_one] at h
  have h1 : ‖βstar‖ ≤ N * ‖β‖ := by
    rw [hβ, norm_mul]
    exact mul_le_mul_of_nonneg_right hNn (norm_nonneg _)
  have h2 : exp (-(e * L)) / N ≤ ‖β‖ := by
    rw [div_le_iff₀ hNpos]
    linarith
  refine le_trans ?_ (h2.trans (delta_lower ha hδ))
  rw [div_eq_mul_inv, ← exp_log hNpos, ← exp_neg, ← exp_add, exp_le_exp]
  have hg' : (e + 1) * cα * g' ≤ (e + 1) * cα * (η * G / 50 + 1) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have hL' : e * L ≤ e * (ρ * G + g' * cα + K * M) := mul_le_mul_of_nonneg_left hL he
  have hc : (e + 1) * cα ≤ (e + 1) * cα * M := le_mul_of_one_le_right (by positivity) hM
  rw [hCα]
  nlinarith

/-- `G ≤ 4H` and `M ≤ H` for `M = log H`, `G ≤ M^2`, `H ≥ 1`. -/
theorem scale_bounds {H M G : ℝ} (hH : 1 ≤ H) (hM : M = Real.log H) (hG : G ≤ M ^ 2) :
    G ≤ 4 * H ∧ M ≤ H := by
  have hHpos : 0 < H := by linarith
  have hM0 : 0 ≤ M := by rw [hM]; exact Real.log_nonneg hH
  have hMH : M ≤ H := by
    rw [hM]
    linarith [Real.log_le_sub_one_of_pos hHpos]
  refine ⟨?_, hMH⟩
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hHpos)
  rw [Real.log_sqrt hHpos.le] at hs
  have h2 : M ≤ 2 * Real.sqrt H := by rw [hM]; linarith
  have h3 : M ^ 2 ≤ (2 * Real.sqrt H) ^ 2 := pow_le_pow_left₀ hM0 h2 2
  rw [mul_pow, Real.sq_sqrt hHpos.le] at h3
  linarith

/-- **The tail and the conclusion** (printed): there are `H_0` and `C_2`, depending only on the
constants, such that at every scale `H ≥ H_0` the data give `|R_0(ξ)|_v ≥ e^{-C_2 H}`. -/
theorem final_compare {e ρ η Cα lam C J K₁ K₂ K₃ : ℝ}
    (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hCα : 0 ≤ Cα)
    (choice : (e + 1) * ρ + Cα * η < lam / 2) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (a Q Uα R₀ξ Vξ δ tail : F) (kstar : ℕ),
        ‖a‖ = exp (-lam) → (kstar : ℝ) ≤ (J + 1) * H →
        Uα = a ^ kstar * (δ + tail) → Q * Uα = R₀ξ * Vξ →
        exp (-((e * ρ + Cα * η) * G + K₁ * M)) ≤ ‖δ‖ →
        ‖tail‖ ≤ exp (-lam * G + ρ * G + K₂ * M) →
        exp (-(C * H)) ≤ ‖Q‖ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ := by
  have hpos : 0 ≤ (e + 1) * ρ + Cα * η := by positivity
  have hγ : 0 < lam - ((e + 1) * ρ + Cα * η) := by linarith
  have hlam : 0 < lam := by linarith
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨exp (max 1 ((K₁ + K₂ + Real.log 2 + (lam - ((e + 1) * ρ + Cα * η))) /
      (lam - ((e + 1) * ρ + Cα * η)))),
    C + lam * (J + 1) + 4 * (e * ρ + Cα * η) + K₁ + Real.log 2 + K₃, exp_pos _,
    by positivity, ?_⟩
  intro H M G hH hM hG1 hG2 a Q Uα R₀ξ Vξ δ tail kstar ha hk hU hid hδ htail hQ hV
  have hm1 := le_max_left 1 ((K₁ + K₂ + Real.log 2 + (lam - ((e + 1) * ρ + Cα * η))) /
      (lam - ((e + 1) * ρ + Cα * η)))
  have hm2 := le_max_right 1 ((K₁ + K₂ + Real.log 2 + (lam - ((e + 1) * ρ + Cα * η))) /
      (lam - ((e + 1) * ρ + Cα * η)))
  have hH1 : 1 ≤ H := le_trans (one_le_exp (by linarith)) hH
  have hMge : max 1 ((K₁ + K₂ + Real.log 2 + (lam - ((e + 1) * ρ + Cα * η))) /
      (lam - ((e + 1) * ρ + Cα * η))) ≤ M := by
    rw [hM, ← Real.log_exp (max _ _)]
    exact Real.log_le_log (exp_pos _) hH
  have hM1 : 1 ≤ M := hm1.trans hMge
  have hMm := (hm2.trans hMge)
  rw [div_le_iff₀ hγ] at hMm
  have dom : (e * ρ + Cα * η) * G + K₁ * M + Real.log 2 ≤ lam * G - ρ * G - K₂ * M := by
    have h2 := mul_le_mul_of_nonneg_left hG1 hγ.le
    have h3 := mul_le_mul_of_nonneg_right hMm (by linarith : (0 : ℝ) ≤ M)
    nlinarith [mul_nonneg l2 (sub_nonneg.mpr hM1), mul_nonneg hγ.le (sub_nonneg.mpr hM1)]
  have hαk : exp (-(lam * kstar)) ≤ ‖a ^ kstar‖ := by
    rw [norm_pow, ha, ← Real.exp_nat_mul]
    exact le_of_eq (by congr 1; ring)
  have htail' : ‖tail‖ ≤ exp (-(lam * G - ρ * G - K₂ * M)) := by
    rw [show -(lam * G - ρ * G - K₂ * M) = -lam * G + ρ * G + K₂ * M by ring]
    exact htail
  rw [hU] at hid
  have key := I4Contacto.transferTail Q R₀ξ Vξ a δ tail kstar hid hQ hαk hδ htail' dom hV
  refine le_trans (exp_le_exp.mpr ?_) key
  obtain ⟨hG4, hMH⟩ := scale_bounds hH1 hM hG2
  have b1 : lam * kstar ≤ lam * ((J + 1) * H) := mul_le_mul_of_nonneg_left hk hlam.le
  have b2 : (e * ρ + Cα * η) * G ≤ (e * ρ + Cα * η) * (4 * H) :=
    mul_le_mul_of_nonneg_left hG4 (by positivity)
  have b3 : K₁ * M ≤ K₁ * H := mul_le_mul_of_nonneg_left hMH hK₁
  have b4 : Real.log 2 ≤ Real.log 2 * H := le_mul_of_one_le_right l2 hH1
  nlinarith

/-- The conclusion in the printed form `log^+ |R_0(ξ)|_v^{-1} ≤ C_2 H`. -/
theorem logplus_of_lower {x : F} {C₂ H : ℝ} (hC : 0 ≤ C₂ * H) (h : exp (-(C₂ * H)) ≤ ‖x‖) :
    max 0 (Real.log ‖x‖⁻¹) ≤ C₂ * H := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (exp_pos _) h
  refine max_le hC ?_
  rw [Real.log_inv, neg_le]
  calc -(C₂ * H) = Real.log (exp (-(C₂ * H))) := (Real.log_exp _).symm
    _ ≤ Real.log ‖x‖ := Real.log_le_log (exp_pos _) h

/-- **Lemma `thintransfer`, arithmetic half** (final form): combines `delta_from_beta` and
`final_compare`. The constants `H_0`, `C_2` depend only on `e, ρ, η, c_α, λ, C, J, K, K', K_2,
K_3`; the conclusion is `log^+ |R_0(ξ)|_v^{-1} ≤ C_2 H`. -/
theorem thintransfer_arith {e ρ η cα Cα lam C J K K' K₂ K₃ : ℝ}
    (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hcα : 0 ≤ cα) (hCα : Cα = (e + 1) * cα / 50)
    (choice : (e + 1) * ρ + Cα * η < lam / 2) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (a Q Uα R₀ξ Vξ δ tail β βstar : F) (kstar n0 N : ℕ) (L g' : ℝ),
        ‖a‖ = exp (-lam) → (kstar : ℝ) ≤ (J + 1) * H →
        Uα = a ^ kstar * (δ + tail) → Q * Uα = R₀ξ * Vξ →
        0 < N → δ * a ^ (kstar - n0) = β → βstar = (N : F) * β →
        exp (-(e * L)) ≤ ‖βstar‖ → L ≤ ρ * G + g' * cα + K * M →
        Real.log N ≤ K' * M + g' * cα → g' ≤ η * G / 50 + 1 →
        ‖tail‖ ≤ exp (-lam * G + ρ * G + K₂ * M) →
        exp (-(C * H)) ≤ ‖Q‖ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H := by
  have hCα0 : 0 ≤ Cα := by rw [hCα]; positivity
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := final_compare (F := F) (K₁ := e * K + K' + (e + 1) * cα)
    he hρ hη hCα0 choice hC hJ (by positivity) hK₂ hK₃
  refine ⟨max H₀ (exp 1), C₂, lt_of_lt_of_le hH₀ (le_max_left _ _), hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 a Q Uα R₀ξ Vξ δ tail β βstar kstar n0 N L g' ha hk hU hid hN0 hδ
    hβ hstar hL hNlog hg htail hQ hV
  have hM1 : 1 ≤ M := by
    rw [hM, ← Real.log_exp 1]
    exact Real.log_le_log (exp_pos _) ((le_max_right _ _).trans hH)
  have ha1 : ‖a‖ ≤ 1 := by rw [ha]; exact exp_le_one_iff.mpr (by linarith [lt_of_le_of_lt (by positivity : 0 ≤ (e + 1) * ρ + Cα * η) choice])
  have hδlow := delta_from_beta hN0 he hcα hM1 hCα ha1 hδ hβ hstar hL hNlog hg
  have low := main H M G ((le_max_left _ _).trans hH) hM hG1 hG2 a Q Uα R₀ξ Vξ δ tail kstar
    ha hk hU hid hδlow htail hQ hV
  have hH0 : 0 ≤ H := le_trans (le_trans hH₀.le (le_max_left _ _)) hH
  exact ⟨low, logplus_of_lower (mul_nonneg hC₂ hH0) low⟩

end CandidateI.Thin.Arith
