import CandidateI.Thin.ArithSeries

/-!
# Lemma `thintransfer`, arithmetic half, with the packet and series halves discharged

`thintransfer_series` is `thintransfer_packets` with the series data of `U` replaced by the data
of the tails: `U = Σ_{p ∈ S} v_p z^{j_p} ynu(y°, ν_p) fmu(f°, μ_p)` (LT2's columns, `ν_p` of
size `d`, `|μ_p| ≤ d`, so of degree `≤ 2d`) with integer `v_p`, `|v_p| ≤ e^{ρG}`,
`#S ≤ e^{K_S M}`; the tails have, through degree `R` (`log(R+1) ≤ K_R M`), a common
denominator `Q_T` and cleared houses `≤ h_T` with `log Q_T, log h_T ≤ K_T M`, and growth
`‖φ(coeff_n)‖ ≤ B (2+n)^c` at the place with `log B ≤ K_T M`. Then
`Q_U = Q_T^{2d}`, `K_Q = 2d K_T`, `K_u = K_S + 4d K_T + (2d+r+1) K_R`, `K_B = K_S + 2d K_T`,
`C' = 2d(c+1) + r + 1` (`polyB_column`, `denB_column`).
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff X)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section

/-- **Lemma `thintransfer`, arithmetic half, at a place, packet and series halves
discharged.** -/
theorem thintransfer_series {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedField F]
    [CompleteSpace F] (φ : E →+* F)
    (liou : ∀ y : 𝓞 E, (y : E) ≠ 0 →
      exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) ≤ ‖φ (y : E)‖)
    (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    {s r d c : ℕ} {ρ η Cα lam C J KS KT KR K₃ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 25)
    (hCα : Cα = (Module.finrank ℚ E + 1) * calpha aα α / 50)
    (choice : (Module.finrank ℚ E + 1) * ρ + Cα * η < lam / 2) (hlamα : ‖φ α‖ = exp (-lam))
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hKS : 0 ≤ KS) (hKT : 0 ≤ KT) (hKR : 0 ≤ KR) (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (Gn : ℕ), (Gn : ℝ) = G →
      ∀ (Pf : Finset ℕ) (R : ℕ) (J0 : ℝ),
        (∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < η * G / 50) →
        J0 ≤ J * H → J0 + η * G / 50 + G < R → Real.log (R + 1) ≤ KR * M →
      ∀ (y : Fin s → E⟦X⟧) (fo : Fin r → E⟦X⟧) (QT : ℕ) (hT B : ℝ),
        1 ≤ QT → Real.log QT ≤ KT * M → 1 ≤ hT → hT ≤ exp (KT * M) → 1 ≤ B →
        B ≤ exp (KT * M) →
        (∀ σ, DenB QT 1 hT 0 R (y σ)) → (∀ ρ', DenB QT 1 hT 0 R (fo ρ')) →
        (∀ σ, PolyB φ B c (y σ)) → (∀ ρ', PolyB φ B c (fo ρ')) →
      ∀ {Γ : Type} (S : Finset Γ) (j : Γ → ℕ) (ν : Γ → Sym (Option (Fin s)) d)
        (μ : Γ → Expo r d) (v : Γ → ℤ), (S.card : ℝ) ≤ exp (KS * M) →
        (∀ p ∈ S, |(v p : ℝ)| ≤ exp (ρ * G)) →
      ∀ U : E⟦X⟧, U = ∑ p ∈ S, (v p : E) • (X ^ j p * (ynu y (ν p) * fmu fo (μ p))) →
        (∀ n < R, coeff n U ≠ 0 → n ∈ Pf) → ob (pk Pf G J0) α U ≠ 0 →
      ∀ (Q : ℕ) (R₀ξ Vξ : F), 0 < Q → Real.log Q ≤ C * H →
        (Q : F) * ∑' n, φ (coeff n U) * φ α ^ n = R₀ξ * Vξ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := thintransfer_packets φ liou α haα hint
    (Ku := KS + 4 * d * KT + (2 * d + r + 1) * KR) (KQ := 2 * d * KT) (KB := KS + 2 * d * KT)
    (C' := ((2 * d * (c + 1) + r + 1 : ℕ) : ℝ)) hρ hη hη1 hCα choice hlamα hC hJ
    (by positivity) (by positivity) (by positivity) (Nat.cast_nonneg _) hK₃
  refine ⟨max H₀ (exp 1), C₂, lt_of_lt_of_le hH₀ (le_max_left _ _), hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 Gn hGn Pf R J0 hpack hJ0 hrange hRlog y fo QT hT B hQT hQTlog
    hT1 hTle hB1 hBle hyD hfD hyP hfP Γ S j ν μ v hS hv U hU hsupp hob Q R₀ξ Vξ hQ0 hQlog hid hV
  have hH1 : exp 1 ≤ H := (le_max_right _ _).trans hH
  have hM1 : 1 ≤ M := by
    rw [hM, ← Real.log_exp 1]
    exact Real.log_le_log (exp_pos _) hH1
  have hQTpos : (0 : ℝ) < QT := by exact_mod_cast hQT
  -- denominators and houses of `U`
  have hDU : DenB QT (2 * d) ((S.card : ℝ) * exp (ρ * G) * ((QT : ℝ) * hT) ^ (2 * d))
      (2 * d + r + 1) R U := by
    rw [hU]
    exact denB_sum_smul S v _ hv fun p _ => denB_column hQT y fo hT1 hyD hfD (j p) (ν p) (μ p)
  -- growth of `U`
  have hPU : PolyB φ ((S.card : ℝ) * exp (ρ * G) * B ^ (2 * d)) (2 * d * (c + 1) + r + 1) U := by
    rw [hU]
    exact polyB_sum_smul φ S v _ hv fun p _ => polyB_column φ y fo hB1 hyP hfP (j p) (ν p) (μ p)
  have hQTle : (QT : ℝ) ≤ exp (KT * M) := by
    rw [← exp_log hQTpos]
    exact exp_le_exp.mpr hQTlog
  refine main H M G ((le_max_left _ _).trans hH) hM hG1 hG2 Gn hGn Pf R J0 hpack hJ0 hrange U
    hsupp hob (QT ^ (2 * d)) (pow_pos hQT _) ?_ ?_ ?_ ?_ Q R₀ξ Vξ hQ0 hQlog hid hV
  · -- `log Q_U ≤ K_Q M`
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith
  · intro n hn
    have := (hDU n hn).1
    push_cast
    exact this
  · intro n hn
    have h := (hDU n hn).2
    push_cast
    refine h.trans ?_
    have hn1 : ((n : ℝ) + 1) ≤ exp (KR * M) := by
      have : ((n : ℝ) + 1) ≤ R + 1 := by
        have : (n : ℝ) < R := by exact_mod_cast hn
        linarith
      refine this.trans ?_
      rw [← exp_log (show (0 : ℝ) < R + 1 by positivity)]
      exact exp_le_exp.mpr hRlog
    have hQH : (QT : ℝ) * hT ≤ exp (2 * KT * M) := by
      calc (QT : ℝ) * hT ≤ exp (KT * M) * exp (KT * M) :=
            mul_le_mul hQTle hTle (by linarith) (exp_pos _).le
        _ = exp (2 * KT * M) := by rw [← exp_add]; ring_nf
    calc (S.card : ℝ) * exp (ρ * G) * ((QT : ℝ) * hT) ^ (2 * d) * ((n : ℝ) + 1) ^ (2 * d + r + 1)
        ≤ exp (KS * M) * exp (ρ * G) * exp (2 * KT * M) ^ (2 * d) *
            exp (KR * M) ^ (2 * d + r + 1) := by
          gcongr
      _ = exp (ρ * G + (KS + 4 * d * KT + (2 * d + r + 1) * KR) * M) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
          push_cast
          ring_nf
  · intro n
    have h := hPU n
    rw [Real.rpow_natCast]
    refine h.trans ?_
    have h2 : (0 : ℝ) ≤ (2 + (n : ℝ)) ^ (2 * d * (c + 1) + r + 1) := by positivity
    have hBd : B ^ (2 * d) ≤ exp (2 * d * KT * M) := by
      calc B ^ (2 * d) ≤ exp (KT * M) ^ (2 * d) := pow_le_pow_left₀ (by linarith) hBle _
        _ = exp (2 * d * KT * M) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have : (S.card : ℝ) * exp (ρ * G) * B ^ (2 * d) ≤ exp (ρ * G + (KS + 2 * d * KT) * M) := by
      calc (S.card : ℝ) * exp (ρ * G) * B ^ (2 * d) ≤
            exp (KS * M) * exp (ρ * G) * exp (2 * d * KT * M) := by
            gcongr
        _ = _ := by rw [← exp_add, ← exp_add]; ring_nf
    exact mul_le_mul_of_nonneg_right this h2

/-- The same at a complex embedding. -/
theorem thintransfer_series_complex {E : Type*} [Field E] [NumberField E] (σ : E →+* ℂ)
    (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    {s r d c : ℕ} {ρ η Cα lam C J KS KT KR K₃ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 25)
    (hCα : Cα = (Module.finrank ℚ E + 1) * calpha aα α / 50)
    (choice : (Module.finrank ℚ E + 1) * ρ + Cα * η < lam / 2) (hlamα : ‖σ α‖ = exp (-lam))
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hKS : 0 ≤ KS) (hKT : 0 ≤ KT) (hKR : 0 ≤ KR) (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (Gn : ℕ), (Gn : ℝ) = G →
      ∀ (Pf : Finset ℕ) (R : ℕ) (J0 : ℝ),
        (∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < η * G / 50) →
        J0 ≤ J * H → J0 + η * G / 50 + G < R → Real.log (R + 1) ≤ KR * M →
      ∀ (y : Fin s → E⟦X⟧) (fo : Fin r → E⟦X⟧) (QT : ℕ) (hT B : ℝ),
        1 ≤ QT → Real.log QT ≤ KT * M → 1 ≤ hT → hT ≤ exp (KT * M) → 1 ≤ B →
        B ≤ exp (KT * M) →
        (∀ σ', DenB QT 1 hT 0 R (y σ')) → (∀ ρ', DenB QT 1 hT 0 R (fo ρ')) →
        (∀ σ', PolyB σ B c (y σ')) → (∀ ρ', PolyB σ B c (fo ρ')) →
      ∀ {Γ : Type} (S : Finset Γ) (j : Γ → ℕ) (ν : Γ → Sym (Option (Fin s)) d)
        (μ : Γ → Expo r d) (v : Γ → ℤ), (S.card : ℝ) ≤ exp (KS * M) →
        (∀ p ∈ S, |(v p : ℝ)| ≤ exp (ρ * G)) →
      ∀ U : E⟦X⟧, U = ∑ p ∈ S, (v p : E) • (X ^ j p * (ynu y (ν p) * fmu fo (μ p))) →
        (∀ n < R, coeff n U ≠ 0 → n ∈ Pf) → ob (pk Pf G J0) α U ≠ 0 →
      ∀ (Q : ℕ) (R₀ξ Vξ : ℂ), 0 < Q → Real.log Q ≤ C * H →
        (Q : ℂ) * ∑' n, σ (coeff n U) * σ α ^ n = R₀ξ * Vξ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H :=
  thintransfer_series σ (fun y hy => liouville_embedding y hy σ) α haα hint hρ hη hη1 hCα choice
    hlamα hC hJ hKS hKT hKR hK₃

end

end CandidateI.Thin.Arith
