import CandidateI.Thin.ArithPacket

/-!
# Lemma `thintransfer`, arithmetic half, with the packet half discharged

`thintransfer_packets` is `thintransfer_place` with the hypotheses (h1), (h2), (h4), (h5),
(h6), (h7), (h8) replaced by their sources:
* the packet property of Lemma `thinpack`(i) for `𝒫` (`hpack`, with `D = ηG/50`), the
  observations `ob (pk 𝒫 G J₀) α` of LT2 (`Observe.lean`, `CompClasses.lean`), `J₀ ≤ JH`, the
  range `J₀ + D + G < R`, the support of `U` on `𝒫` below `R`, and `ob(U) ≠ 0`
  (`first_packet` gives `n_0`, `k_*`, (h1), (h2), (h4), `β ≠ 0`);
* the series data through degree `R`: a common denominator `Q_U` with `log Q_U ≤ K_Q M` and
  cleared houses `≤ e^{ρG + K_u M}` (`beta_star` gives the integrality of `β_*` and (h6), (h7),
  with `g' = ⌈ηG/50⌉`, (h8)).
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section

theorem calpha_nonneg {E : Type*} [Field E] [NumberField E] (α : E) {aα : ℕ} (haα : 0 < aα) :
    0 ≤ calpha aα α :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast haα)) (le_max_left _ _)

theorem log_le_calpha {E : Type*} [Field E] [NumberField E] (α : E) (aα : ℕ) :
    Real.log aα ≤ calpha aα α :=
  le_add_of_nonneg_right (le_max_left _ _)

/-- `M^2 + 1 ≤ e^{2M}`. -/
theorem sq_add_one_le_exp (M : ℝ) (hM : 0 ≤ M) : M ^ 2 + 1 ≤ exp (2 * M) := by
  have h := Real.add_one_le_exp M
  have : exp (2 * M) = exp M * exp M := by rw [← exp_add]; ring_nf
  rw [this]
  nlinarith

/-- **Lemma `thintransfer`, arithmetic half, at a place, packet half discharged.** -/
theorem thintransfer_packets {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedField F]
    [CompleteSpace F] (φ : E →+* F)
    (liou : ∀ y : 𝓞 E, (y : E) ≠ 0 →
      exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) ≤ ‖φ (y : E)‖)
    (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    {ρ η Cα lam C J Ku KQ KB C' K₃ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 25)
    (hCα : Cα = (Module.finrank ℚ E + 1) * calpha aα α / 50)
    (choice : (Module.finrank ℚ E + 1) * ρ + Cα * η < lam / 2) (hlamα : ‖φ α‖ = exp (-lam))
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hKu : 0 ≤ Ku) (hKQ : 0 ≤ KQ) (hKB : 0 ≤ KB) (hC' : 0 ≤ C')
    (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (Gn : ℕ), (Gn : ℝ) = G →
      ∀ (Pf : Finset ℕ) (R : ℕ) (J0 : ℝ),
        (∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < η * G / 50) →
        J0 ≤ J * H → J0 + η * G / 50 + G < R →
      ∀ U : E⟦X⟧, (∀ n < R, coeff n U ≠ 0 → n ∈ Pf) → ob (pk Pf G J0) α U ≠ 0 →
      ∀ QU : ℕ, 0 < QU → Real.log QU ≤ KQ * M →
        (∀ n < R, IsIntegral ℤ ((QU : E) * coeff n U)) →
        (∀ n < R, house ((QU : E) * coeff n U) ≤ exp (ρ * G + Ku * M)) →
        (∀ n, ‖φ (coeff n U)‖ ≤ exp (ρ * G + KB * M) * (2 + (n : ℝ)) ^ C') →
      ∀ (Q : ℕ) (R₀ξ Vξ : F), 0 < Q → Real.log Q ≤ C * H →
        (Q : F) * ∑' n, φ (coeff n U) * φ α ^ n = R₀ξ * Vξ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H := by
  have hcα := calpha_nonneg α haα
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := thintransfer_place φ liou α (cα := calpha aα α)
    (K := Ku + 2) (K' := KQ) hρ hη hcα hCα choice hlamα hC hJ (by linarith) hKQ hKB hC' hK₃
  refine ⟨max H₀ (exp 1), C₂, lt_of_lt_of_le hH₀ (le_max_left _ _), hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 Gn hGn Pf R J0 hpack hJ0 hrange U hsupp hob QU hQU hQUlog hQUint
    hQUhouse hgrow Q R₀ξ Vξ hQ0 hQlog hid hV
  have hH1 : exp 1 ≤ H := (le_max_right _ _).trans hH
  have hM1 : 1 ≤ M := by
    rw [hM, ← Real.log_exp 1]
    exact Real.log_le_log (exp_pos _) hH1
  have hG0 : 0 ≤ G := by rw [← hGn]; exact Nat.cast_nonneg _
  have hD0 : 0 ≤ η * G / 50 := by positivity
  have hDG : 2 * (η * G / 50) ≤ G := by nlinarith
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hlamα
    exact (exp_pos _).ne' hlamα.symm
  have hφα : φ α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlamα
    exact (exp_pos _).ne' hlamα.symm
  obtain ⟨n0, kstar, hn0k, hn0J, hkD, hkR, hgap, hsum, hβne⟩ :=
    first_packet hG0 hDG hpack U hsupp hrange hob
  set g' : ℕ := ⌈η * G / 50⌉₊ with hg'
  have hgk : kstar - n0 ≤ g' := by
    have h1 : ((kstar - n0 : ℕ) : ℝ) < η * G / 50 := by
      rw [Nat.cast_sub hn0k]
      exact hkD
    have h2 : η * G / 50 ≤ (g' : ℝ) := Nat.le_ceil _
    have : ((kstar - n0 : ℕ) : ℝ) < g' := lt_of_lt_of_le h1 h2
    exact_mod_cast this.le
  have hgle : (g' : ℝ) ≤ η * G / 50 + 1 := (Nat.ceil_lt_add_one hD0).le
  set β : E := ∑ n ∈ Ico n0 (kstar + 1), coeff n U * α ^ (n - n0) with hβdef
  have hkRn : kstar < R := by exact_mod_cast hkR
  obtain ⟨hβint, hβhouse⟩ := beta_star α haα hint (fun n => coeff n U) (n0 := n0)
    (kstar := kstar) (g' := g') (Bu := exp (ρ * G + Ku * M)) (exp_pos _).le
    (fun n hn => hQUint n (by have := mem_Ico.mp hn; omega))
    (fun n hn => hQUhouse n (by have := mem_Ico.mp hn; omega)) hgk
  set N : ℕ := QU * aα ^ g' with hN
  set βstar : 𝓞 E := ⟨(N : E) * β, (mem_integralClosure_iff ℤ E).mpr hβint⟩ with hβstar
  have hN0 : 0 < N := Nat.mul_pos hQU (pow_pos haα _)
  -- (h4)
  have hδ : gapDelta (fun n => φ (coeff n U)) (φ α) kstar * φ α ^ (kstar - n0) = φ β := by
    refine mul_left_cancel₀ (pow_ne_zero n0 hφα) ?_
    rw [gapDelta_mul _ hφα hn0k, ← map_pow, ← map_mul, hsum, map_sum]
    exact sum_congr rfl fun n _ => by rw [map_mul, map_pow]
  -- (h6)
  have hL : max 0 (Real.log (house (βstar : E))) ≤ ρ * G + (g' : ℝ) * calpha aα α +
      (Ku + 2) * M := by
    have hcard : ((kstar + 1 - n0 : ℕ) : ℝ) ≤ exp (2 * M) := by
      have h1 : ((kstar + 1 - n0 : ℕ) : ℝ) = (kstar : ℝ) - n0 + 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h1]
      have h2 := sq_add_one_le_exp M (by linarith)
      linarith
    have hhouse : house (βstar : E) ≤
        exp (ρ * G + (g' : ℝ) * calpha aα α + (Ku + 2) * M) := by
      refine hβhouse.trans ?_
      calc ((kstar + 1 - n0 : ℕ) : ℝ) * exp (ρ * G + Ku * M) * exp (g' * calpha aα α)
          ≤ exp (2 * M) * exp (ρ * G + Ku * M) * exp (g' * calpha aα α) := by
            gcongr
        _ = exp (ρ * G + (g' : ℝ) * calpha aα α + (Ku + 2) * M) := by
            rw [← exp_add, ← exp_add]
            ring_nf
    have hR0 : 0 ≤ ρ * G + (g' : ℝ) * calpha aα α + (Ku + 2) * M := by positivity
    refine max_le hR0 ?_
    rcases (house_nonneg (βstar : E)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]
      exact hR0
    · calc Real.log (house (βstar : E)) ≤ Real.log (exp _) := Real.log_le_log h0 hhouse
        _ = _ := Real.log_exp _
  -- (h7)
  have hNlog : Real.log N ≤ KQ * M + (g' : ℝ) * calpha aα α := by
    rw [hN, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by exact_mod_cast hQU.ne')
      (by positivity), Real.log_pow]
    have := mul_le_mul_of_nonneg_left (log_le_calpha α aα) (Nat.cast_nonneg g')
    linarith
  have hkJ : (kstar : ℝ) < J * H + G := by linarith
  exact main H M G ((le_max_left _ _).trans hH) hM hG1 hG2 Gn hGn (fun n => coeff n U) kstar n0
    N Q β βstar (g' : ℝ) R₀ξ Vξ hkJ
    (fun n h1 h2 => hgap n h1 (by
      have : n ≤ kstar + Gn := by omega
      have : (n : ℝ) ≤ kstar + Gn := by exact_mod_cast this
      rw [hGn] at this
      exact this))
    (fun n _ => hgrow n) hδ hN0 rfl hβne hL hNlog hgle hQ0 hQlog hid hV

/-- The same at a complex embedding (`liou` discharged by `liouville_embedding`). -/
theorem thintransfer_packets_complex {E : Type*} [Field E] [NumberField E] (σ : E →+* ℂ)
    (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    {ρ η Cα lam C J Ku KQ KB C' K₃ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 25)
    (hCα : Cα = (Module.finrank ℚ E + 1) * calpha aα α / 50)
    (choice : (Module.finrank ℚ E + 1) * ρ + Cα * η < lam / 2) (hlamα : ‖σ α‖ = exp (-lam))
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hKu : 0 ≤ Ku) (hKQ : 0 ≤ KQ) (hKB : 0 ≤ KB) (hC' : 0 ≤ C')
    (hK₃ : 0 ≤ K₃) :
    ∃ H₀ C₂ : ℝ, 0 < H₀ ∧ 0 ≤ C₂ ∧ ∀ H M G : ℝ, H₀ ≤ H → M = Real.log H → M ^ 2 - 1 ≤ G →
      G ≤ M ^ 2 → ∀ (Gn : ℕ), (Gn : ℝ) = G →
      ∀ (Pf : Finset ℕ) (R : ℕ) (J0 : ℝ),
        (∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < η * G / 50) →
        J0 ≤ J * H → J0 + η * G / 50 + G < R →
      ∀ U : E⟦X⟧, (∀ n < R, coeff n U ≠ 0 → n ∈ Pf) → ob (pk Pf G J0) α U ≠ 0 →
      ∀ QU : ℕ, 0 < QU → Real.log QU ≤ KQ * M →
        (∀ n < R, IsIntegral ℤ ((QU : E) * coeff n U)) →
        (∀ n < R, house ((QU : E) * coeff n U) ≤ exp (ρ * G + Ku * M)) →
        (∀ n, ‖σ (coeff n U)‖ ≤ exp (ρ * G + KB * M) * (2 + (n : ℝ)) ^ C') →
      ∀ (Q : ℕ) (R₀ξ Vξ : ℂ), 0 < Q → Real.log Q ≤ C * H →
        (Q : ℂ) * ∑' n, σ (coeff n U) * σ α ^ n = R₀ξ * Vξ → ‖Vξ‖ ≤ exp (K₃ * H) →
        exp (-(C₂ * H)) ≤ ‖R₀ξ‖ ∧ max 0 (Real.log ‖R₀ξ‖⁻¹) ≤ C₂ * H :=
  thintransfer_packets σ (fun y hy => liouville_embedding y hy σ) α haα hint hρ hη hη1 hCα
    choice hlamα hC hJ hKu hKQ hKB hC' hK₃

end

end CandidateI.Thin.Arith
