import CandidateI.Thin.ArithGap
import CandidateI.Thin.ArithFinal
import CandidateI.Thin.ArithLiouville
import CandidateI.Thin.ArithTrunc

/-!
# Lemma `thintransfer` (Article I-R9), arithmetic half at a complex embedding

Assembles Lemma `gaplemma`(1) (`gaplemma_one`), the product formula for algebraic integers
(`liouville_embedding`) and the final comparison (`thintransfer_arith`) at the fixed complex
embedding `σ : E →+* ℂ` with `|σ α| = e^{-λ}`.

The data of one scale `H` (with `M = log H`, `M^2 - 1 ≤ G ≤ M^2`) and of one `R_0` are:
the Taylor coefficients `u_n ∈ E` of `U = P(z, y°, f°)`, the index `k_* < JH + G` of the end of
the first packet with nonzero observation, the gap `u_n = 0` for `k_* < n ≤ k_* + G`
(Lemma `thinpack`(i)), the growth `|σ u_n| ≤ e^{ρG + K_B M} (2+n)^{C'}` beyond the gap, the
first index `n_0 ≤ k_*` of the packet with `δ_U α^{k_*-n_0} = β` (earlier packets have zero
observation), the algebraic integer `β_* = N β` (`N = Q_U a_α^{g'}`, `β ≠ 0`) with
`log^+ house(β_*) ≤ ρG + g' c_α + K M`, `log N ≤ K' M + g' c_α`, `g' = ⌈ηG/50⌉`, and
the identity `Q U(α) = R_0(ξ) V(ξ)` with a positive integer `Q` and `|V(ξ)| ≤ e^{K_3 H}`.
The threshold `H_0` and `C_2` depend only on the constants, not on these data.
-/

set_option autoImplicit false
open Real Finset NumberField

namespace CandidateI.Thin.Arith
noncomputable section

/-- `(2 + k)(1 + G) ≤ 6 (J+3) H^2` for `k ≤ (J+1) H`, `G ≤ 4H + 1`, `H ≥ 1`. -/
theorem poly_scale {k G J H : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ (J + 1) * H) (hG0 : 0 ≤ G)
    (hG : G ≤ 4 * H + 1) (hH : 1 ≤ H) :
    (2 + k) * (1 + G) ≤ 6 * (J + 3) * H ^ 2 := by
  have h1 : 2 + k ≤ (J + 3) * H := by nlinarith
  have h2 : 1 + G ≤ 6 * H := by linarith
  calc (2 + k) * (1 + G) ≤ ((J + 3) * H) * (6 * H) :=
        mul_le_mul h1 h2 (by linarith) (by nlinarith)
    _ = 6 * (J + 3) * H ^ 2 := by ring

/-- The tail bound of Lemma `gaplemma`(1) in the form used by the final comparison:
`|t| ≤ e^{-λG + ρG + K_2 M}` with `K_2 = log c + K_B + C'(log(6(J+3)) + 2)`. -/
theorem tail_form {lam ρ G M H J KB C' c k : ℝ} (hlam : 0 < lam) (hc : 1 ≤ c) (hC' : 0 ≤ C')
    (hJ : 0 ≤ J) (hH : 1 ≤ H) (hM : M = Real.log H) (hM1 : 1 ≤ M) (hk0 : 0 ≤ k)
    (hk : k ≤ (J + 1) * H) (hG0 : 0 ≤ G) (hG : G ≤ 4 * H) :
    c * exp (ρ * G + KB * M) * ((2 + k) * (1 + (G + 1))) ^ C' * exp (-lam * (G + 1)) ≤
      exp (-lam * G + ρ * G + (Real.log c + KB + C' * (Real.log (6 * (J + 3)) + 2)) * M) := by
  have hHpos : 0 < H := by linarith
  have hJ3 : 0 < 6 * (J + 3) := by linarith
  have hp := poly_scale (G := G + 1) hk0 hk (by linarith) (by linarith) hH
  have hpos : 0 < (2 + k) * (1 + (G + 1)) := by positivity
  have hpow : ((2 + k) * (1 + (G + 1))) ^ C' ≤ exp (C' * (Real.log (6 * (J + 3)) + 2 * M)) := by
    calc ((2 + k) * (1 + (G + 1))) ^ C' ≤ (6 * (J + 3) * H ^ 2) ^ C' :=
          Real.rpow_le_rpow hpos.le hp hC'
      _ = exp (C' * (Real.log (6 * (J + 3)) + 2 * M)) := by
          rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hJ3.ne' (by positivity),
            Real.log_pow, hM]
          congr 1
          push_cast
          ring
  have hl6 : 0 ≤ Real.log (6 * (J + 3)) := Real.log_nonneg (by linarith)
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  calc c * exp (ρ * G + KB * M) * ((2 + k) * (1 + (G + 1))) ^ C' * exp (-lam * (G + 1))
      ≤ exp (Real.log c) * exp (ρ * G + KB * M) *
          exp (C' * (Real.log (6 * (J + 3)) + 2 * M)) * exp (-lam * G) := by
        rw [exp_log (by linarith)]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
          (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)
    _ = exp (Real.log c + (ρ * G + KB * M) + C' * (Real.log (6 * (J + 3)) + 2 * M) +
          -lam * G) := by
        rw [← exp_add, ← exp_add, ← exp_add]
    _ ≤ _ := by
        rw [exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hM1 hlc, mul_le_mul_of_nonneg_left hM1
          (mul_nonneg hC' hl6)]

/-- **Lemma `thintransfer`, arithmetic half, at a place.** `φ : E →+* F` is the embedding of
`E` in the completion at the place `v`; `liou` is the product-formula lower bound for nonzero
algebraic integers at `v` (proved for complex embeddings, `liouville_embedding`, and for
Mathlib's finite places, `liouville_fin`). `Q` is the positive integer of the truncation step,
with `log Q ≤ C H` (`trunc_large`: `C = c_α + 1`). -/
theorem thintransfer_place {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedField F]
    [CompleteSpace F] (φ : E →+* F)
    (liou : ∀ y : 𝓞 E, (y : E) ≠ 0 →
      exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) ≤ ‖φ (y : E)‖)
    (α : E) {ρ η cα Cα lam C J K K' KB C' K₃ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hcα : 0 ≤ cα) (hCα : Cα = (Module.finrank ℚ E + 1) * cα / 50)
    (choice : (Module.finrank ℚ E + 1) * ρ + Cα * η < lam / 2) (hlamα : ‖φ α‖ = exp (-lam))
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hKB : 0 ≤ KB) (hC' : 0 ≤ C')
    (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (Gn : ℕ), (Gn : ℝ) = G →
      ∀ (u : ℕ → E) (kstar n0 N Q : ℕ) (β : E) (βstar : 𝓞 E) (g' : ℝ) (R₀ξ Vξ : F),
        (kstar : ℝ) < J * H + G →
        (∀ n, kstar < n → n < kstar + (Gn + 1) → u n = 0) →
        (∀ n, kstar + (Gn + 1) ≤ n → ‖φ (u n)‖ ≤ exp (ρ * G + KB * M) * (2 + (n : ℝ)) ^ C') →
        gapDelta (fun n => φ (u n)) (φ α) kstar * φ α ^ (kstar - n0) = φ β →
        0 < N → ((βstar : E)) = (N : E) * β → β ≠ 0 →
        max 0 (Real.log (house (βstar : E))) ≤ ρ * G + g' * cα + K * M →
        Real.log N ≤ K' * M + g' * cα → g' ≤ η * G / 50 + 1 →
        0 < Q → Real.log Q ≤ C * H →
        (Q : F) * ∑' n, φ (u n) * φ α ^ n = R₀ξ * Vξ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H := by
  set e : ℝ := (Module.finrank ℚ E : ℝ) with he_def
  have he : 0 ≤ e := Nat.cast_nonneg _
  have hpos : 0 ≤ (e + 1) * ρ + Cα * η := by rw [hCα]; positivity
  have hlam : 0 < lam := by linarith
  have hc : 1 ≤ cInf C' lam := by
    have h0 := (summable_weight C' hlam).le_tsum 0 fun _ _ => by positivity
    simpa [cInf] using h0
  have hJ3 : 0 ≤ J + 3 := by linarith
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := thintransfer_arith (F := F) (C := e * C) (J := J + 3)
    (K := K) (K' := K')
    (K₂ := Real.log (cInf C' lam) + KB + C' * (Real.log (6 * (J + 3 + 3)) + 2))
    (K₃ := K₃) he hρ hη hcα hCα choice (mul_nonneg he hC) hJ3 hK hK' (by
      have := Real.log_nonneg hc
      have := Real.log_nonneg (show (1 : ℝ) ≤ 6 * (J + 3 + 3) by linarith)
      positivity) hK₃
  refine ⟨max H₀ (exp 1), C₂, lt_of_lt_of_le hH₀ (le_max_left _ _), hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 Gn hGn u kstar n0 N Q β βstar g' R₀ξ Vξ hk0 gap grow hδ hN0 hβ
    hβne hL hNlog hg hQ0 hQlog hid hV
  have hH1 : 1 ≤ H := le_trans (one_le_exp (by norm_num)) ((le_max_right _ _).trans hH)
  have hM1 : 1 ≤ M := by
    rw [hM, ← Real.log_exp 1]
    exact Real.log_le_log (exp_pos _) ((le_max_right _ _).trans hH)
  obtain ⟨hG4, _⟩ := scale_bounds hH1 hM hG2
  have hG0 : 0 ≤ G := by rw [← hGn]; exact Nat.cast_nonneg _
  have hk : (kstar : ℝ) ≤ (J + 3 + 1) * H := by nlinarith
  have ha0 : φ α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlamα
    exact (exp_pos _).ne' hlamα.symm
  -- Lemma gaplemma(1) with gap `G + 1`
  obtain ⟨_, tailb⟩ := gaplemma_one hlam hlamα (fun n => φ (u n)) kstar (Gn + 1) (by omega)
    (fun n h1 h2 => by rw [gap n h1 h2, map_zero]) hC' grow
  set Uα := ∑' n, φ (u n) * φ α ^ n
  set δ := gapDelta (fun n => φ (u n)) (φ α) kstar
  set t := (φ α ^ kstar)⁻¹ * Uα - δ
  have hU : Uα = φ α ^ kstar * (δ + t) := by
    simp only [t]
    rw [add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha0), one_mul]
  have htail : ‖t‖ ≤ exp (-lam * G + ρ * G +
      (Real.log (cInf C' lam) + KB + C' * (Real.log (6 * (J + 3 + 3)) + 2)) * M) := by
    refine tailb.trans ?_
    have := tail_form (ρ := ρ) (KB := KB) (G := G) hlam hc hC' hJ3 hH1 hM hM1
      (Nat.cast_nonneg kstar) hk hG0 hG4
    have e1 : ((Gn + 1 : ℕ) : ℝ) = G + 1 := by push_cast; rw [hGn]
    rw [e1]
    linarith
  -- the product formula for `β_*`
  have hβ0 : (βstar : E) ≠ 0 := by
    rw [hβ]
    exact mul_ne_zero (by exact_mod_cast hN0.ne') hβne
  have hstar := liou βstar hβ0
  have hβσ : φ (βstar : E) = (N : F) * φ β := by rw [hβ, map_mul, map_natCast]
  -- the product formula for `Q`
  have hQ : exp (-(e * C * H)) ≤ ‖(Q : F)‖ := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
    have hqE : ((Q : 𝓞 E) : E) = (Q : E) := by norm_cast
    have hq0 : ((Q : 𝓞 E) : E) ≠ 0 := by
      rw [hqE]
      exact_mod_cast hQ0.ne'
    have h := liou (Q : 𝓞 E) hq0
    rw [hqE, map_natCast, house_natCast', max_eq_right (Real.log_nonneg hQ1)] at h
    refine le_trans ?_ h
    rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hQlog he
  exact main H M G ((le_max_left _ _).trans hH) hM hG1 hG2 (φ α) (Q : F) Uα R₀ξ Vξ δ t
    (φ β) (φ (βstar : E)) kstar n0 N (max 0 (Real.log (house (βstar : E)))) g' hlamα hk hU hid hN0 hδ hβσ hstar hL hNlog hg htail
    hQ hV

/-- **Lemma `thintransfer`, arithmetic half, at a complex embedding** (`σ : E →+* ℂ`). -/
theorem thintransfer_complex {E : Type*} [Field E] [NumberField E] (σ : E →+* ℂ) (α : E)
    {ρ η cα Cα lam C J K K' KB C' K₃ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hcα : 0 ≤ cα) (hCα : Cα = (Module.finrank ℚ E + 1) * cα / 50)
    (choice : (Module.finrank ℚ E + 1) * ρ + Cα * η < lam / 2) (hlamα : ‖σ α‖ = exp (-lam))
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hKB : 0 ≤ KB) (hC' : 0 ≤ C')
    (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (Gn : ℕ), (Gn : ℝ) = G →
      ∀ (u : ℕ → E) (kstar n0 N Q : ℕ) (β : E) (βstar : 𝓞 E) (g' : ℝ) (R₀ξ Vξ : ℂ),
        (kstar : ℝ) < J * H + G →
        (∀ n, kstar < n → n < kstar + (Gn + 1) → u n = 0) →
        (∀ n, kstar + (Gn + 1) ≤ n → ‖σ (u n)‖ ≤ exp (ρ * G + KB * M) * (2 + (n : ℝ)) ^ C') →
        gapDelta (fun n => σ (u n)) (σ α) kstar * σ α ^ (kstar - n0) = σ β →
        0 < N → ((βstar : E)) = (N : E) * β → β ≠ 0 →
        max 0 (Real.log (house (βstar : E))) ≤ ρ * G + g' * cα + K * M →
        Real.log N ≤ K' * M + g' * cα → g' ≤ η * G / 50 + 1 →
        0 < Q → Real.log Q ≤ C * H →
        (Q : ℂ) * ∑' n, σ (u n) * σ α ^ n = R₀ξ * Vξ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H :=
  thintransfer_place σ (fun y hy => liouville_embedding y hy σ) α hρ hη hcα hCα choice hlamα
    hC hJ hK hK' hKB hC' hK₃

/-- **Lemma `thintransfer`, arithmetic half, at a finite place** `w` (Mathlib's normalization
`‖embedding w x‖ = w x = |x|_v^{[E_v:ℚ_p]}`; the hypotheses and the conclusion are read in it). -/
theorem thintransfer_finite {E : Type*} [Field E] [NumberField E] (w : FinitePlace E) (α : E)
    {ρ η cα Cα lam C J K K' KB C' K₃ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hcα : 0 ≤ cα) (hCα : Cα = (Module.finrank ℚ E + 1) * cα / 50)
    (choice : (Module.finrank ℚ E + 1) * ρ + Cα * η < lam / 2)
    (hlamα : ‖FinitePlace.embedding (FinitePlace.maximalIdeal w) α‖ = exp (-lam))
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hKB : 0 ≤ KB) (hC' : 0 ≤ C')
    (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (Gn : ℕ), (Gn : ℝ) = G →
      ∀ (u : ℕ → E) (kstar n0 N Q : ℕ) (β : E) (βstar : 𝓞 E) (g' : ℝ)
        (R₀ξ Vξ : (FinitePlace.maximalIdeal w).adicCompletion E),
        (kstar : ℝ) < J * H + G →
        (∀ n, kstar < n → n < kstar + (Gn + 1) → u n = 0) →
        (∀ n, kstar + (Gn + 1) ≤ n →
          ‖FinitePlace.embedding (FinitePlace.maximalIdeal w) (u n)‖ ≤
            exp (ρ * G + KB * M) * (2 + (n : ℝ)) ^ C') →
        gapDelta (fun n => FinitePlace.embedding (FinitePlace.maximalIdeal w) (u n))
            (FinitePlace.embedding (FinitePlace.maximalIdeal w) α) kstar *
          FinitePlace.embedding (FinitePlace.maximalIdeal w) α ^ (kstar - n0) =
            FinitePlace.embedding (FinitePlace.maximalIdeal w) β →
        0 < N → ((βstar : E)) = (N : E) * β → β ≠ 0 →
        max 0 (Real.log (house (βstar : E))) ≤ ρ * G + g' * cα + K * M →
        Real.log N ≤ K' * M + g' * cα → g' ≤ η * G / 50 + 1 →
        0 < Q → Real.log Q ≤ C * H →
        (Q : (FinitePlace.maximalIdeal w).adicCompletion E) *
            ∑' n, FinitePlace.embedding (FinitePlace.maximalIdeal w) (u n) *
              FinitePlace.embedding (FinitePlace.maximalIdeal w) α ^ n = R₀ξ * Vξ →
        ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H :=
  thintransfer_place (FinitePlace.embedding (FinitePlace.maximalIdeal w))
    (fun y hy => by rw [FinitePlace.norm_embedding_eq]; exact liouville_fin y hy w) α hρ hη hcα
    hCα choice hlamα hC hJ hK hK' hKB hC' hK₃

end

end CandidateI.Thin.Arith
