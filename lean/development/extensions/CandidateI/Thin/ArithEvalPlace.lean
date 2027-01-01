import CandidateI.Thin.ArithSeriesPlace
import CandidateI.Thin.ArithEval

/-!
# Lemma `thintransfer`, arithmetic half: the identity at `ξ`

`thintransfer_eval` is `thintransfer_series` with the series identity
`Q Σ_n φ(u_n) φ(α)^n = R_0(ξ) V(ξ)` replaced by the printed polynomial identity at
`ξ - τ(α) = (y°, f°)(α)`: `Q P(α, ξ - τ(α)) = R_0(ξ) V(ξ)`, where
`P(α, Y) = Σ_p v_p α^{j_p} Y^{(ν_p, μ_p)}` is evaluated at `Y = (yv, fv)` (`colVal`) and the value
relation is `yv_σ = y°_σ(α)`, `fv_ρ = f°_ρ(α)` (`evalA`). The step `U(α) = P(α, ξ - τ(α))` is
`evalA_U`.
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff X)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section

/-- **Lemma `thintransfer`, arithmetic half, at a place**: packet and series halves discharged,
the identity at `ξ` in the printed polynomial form. -/
theorem thintransfer_eval {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedField F]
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
      ∀ (yv : Fin s → F) (fv : Fin r → F), (∀ σ, yv σ = evalA φ α (y σ)) →
        (∀ ρ', fv ρ' = evalA φ α (fo ρ')) →
      ∀ (Q : ℕ) (R₀ξ Vξ : F), 0 < Q → Real.log Q ≤ C * H →
        (Q : F) * ∑ p ∈ S, (v p : F) * colVal (φ α) yv fv (j p) (ν p) (μ p) = R₀ξ * Vξ →
        ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H := by
  have he : (0 : ℝ) ≤ Module.finrank ℚ E := Nat.cast_nonneg _
  have hcα := calpha_nonneg α haα
  have hlam : 0 < lam := by
    have : 0 ≤ Cα := by rw [hCα]; positivity
    nlinarith
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := thintransfer_series φ liou α haα hint (s := s) (r := r)
    (d := d) (c := c) hρ hη hη1 hCα choice hlamα hC hJ hKS hKT hKR hK₃
  refine ⟨H₀, C₂, hH₀, hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 Gn hGn Pf R J0 hpack hJ0 hrange hRlog y fo QT hT B hQT hQTlog
    hT1 hTle hB1 hBle hyD hfD hyP hfP Γ S j ν μ v hS hv U hU hsupp hob yv fv hyv hfv Q R₀ξ Vξ hQ0
    hQlog hid hV
  refine main H M G hH hM hG1 hG2 Gn hGn Pf R J0 hpack hJ0 hrange hRlog y fo QT hT B hQT hQTlog
    hT1 hTle hB1 hBle hyD hfD hyP hfP S j ν μ v hS hv U hU hsupp hob Q R₀ξ Vξ hQ0 hQlog ?_ hV
  have e1 : yv = fun σ => evalA φ α (y σ) := funext hyv
  have e2 : fv = fun ρ' => evalA φ α (fo ρ') := funext hfv
  have hU' : ∑' n, φ (coeff n U) * φ α ^ n = evalA φ α U := rfl
  rw [hU', hU, evalA_U φ hlam hlamα y fo hB1 hyP hfP S j ν μ v, ← e1, ← e2]
  exact hid

end

end CandidateI.Thin.Arith
