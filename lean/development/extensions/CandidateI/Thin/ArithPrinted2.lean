import CandidateI.Thin.ArithPrinted

/-!
# `thintransfer_count` on LT2's packet data

`thintransfer_count_lt2`: `thintransfer_count` with `𝒫 = pfSet 𝓔 A ((k'+2)d) R` (LT2,
`CompPkData.lean`), the packet property `hpack` replaced by the pairwise conclusion `hpw` of
`phases_packets_fam` (the hypothesis of `thinrank_printed`, through `pf_props`), and the supports
of the columns replaced by the supports of the tails on `A` below `R` and `j_i ∈ 𝓔`
(`col_supp`, from LT2's `suppOn_ynu`, `suppOn_fmu`).
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff X)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

/-- The support of a column `z^j ynu(y°, ν) fmu(f°, μ)` below `R` lies in
`𝒫 = (𝓔 + 𝒯_L) ∩ [0, R)` for `j ∈ 𝓔`, `L ≥ 2d`. -/
theorem col_supp {K : Type*} [Field K] {s r d R L : ℕ} (Ef : Finset ℕ) (A : Set ℕ)
    (hL : 2 * d ≤ L) (y : Fin s → K⟦X⟧) (fo : Fin r → K⟦X⟧) (hy : ∀ σ, SuppOn R A (y σ))
    (hf : ∀ ρ, SuppOn R A (fo ρ)) (j : ℕ) (hj : j ∈ Ef) (ν : Sym (Option (Fin s)) d)
    (μ : Expo r d) :
    ∀ n < R, coeff n (X ^ j * (ynu y ν * fmu fo μ)) ≠ 0 → n ∈ pfSet Ef A L R := by
  intro n hn h
  have hs := suppOn_mul (suppOn_X_pow (K := K) R j)
    (suppOn_mul (suppOn_ynu y hy ν) (suppOn_fmu fo hf μ)) n hn h
  obtain ⟨j', hj', m, hm, hjm⟩ := Set.mem_image2.mp hs
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_image2.mp hm
  have hjj : j' = j := hj'
  refine mem_pfSet.mpr ⟨hn, j, hj, a + b, sums_mono_len (by omega) (sums_add ha hb), ?_⟩
  rw [← hjm, ← hab, hjj]

/-- **`thintransfer_count` on LT2's packet data.** -/
theorem thintransfer_count_lt2 {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedField F]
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
      ∀ (Ef : Finset ℕ) (A Cl : Set ℕ) (k' q R : ℕ) (J0 : ℝ), Cl ⊆ A →
        (∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums A ((k' + 2) * d), ∀ n' ∈ Sums A ((k' + 2) * d),
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ G →
            |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * G / 50 ∧ (q : ℤ) ∣ (n : ℤ) - n' ∧
              (n ∈ Sums Cl ((k' + 2) * d) → n' ∈ Sums Cl ((k' + 2) * d) → j + n = j' + n')) →
        J0 ≤ J * H → J0 + η * G / 50 + G < R → Real.log (R + 1) ≤ KR * M →
      ∀ (y : Fin s → E⟦X⟧) (fo : Fin r → E⟦X⟧) (QT : ℕ) (hT B : ℝ),
        1 ≤ QT → Real.log QT ≤ KT * M → 1 ≤ hT → hT ≤ exp (KT * M) → 1 ≤ B →
        B ≤ exp (KT * M) →
        (∀ σ, DenB QT 1 hT 0 R (y σ)) → (∀ ρ', DenB QT 1 hT 0 R (fo ρ')) →
        (∀ σ, PolyB φ B c (y σ)) → (∀ ρ', PolyB φ B c (fo ρ')) →
        (∀ σ, SuppOn R A (y σ)) → (∀ ρ', SuppOn R A (fo ρ')) →
      ∀ (τy : Fin s → E) (τf : Fin r → E) (ξ : Fin s ⊕ Fin r → F),
        (∀ σ, ξ (Sum.inl σ) - φ (τy σ) = evalA φ α (y σ)) →
        (∀ ρ', ξ (Sum.inr ρ') - φ (τf ρ') = evalA φ α (fo ρ')) →
      ∀ (N : ℕ) (j : Fin N → ℕ) (ν : Fin N → Sym (Option (Fin s)) d) (μ : Fin N → Expo r d),
        LinearIndependent E (fun i => ob (pk (pfSet Ef A ((k' + 2) * d) R) G J0) α (X ^ j i * (ynu y (ν i) * fmu fo (μ i)))) →
        (∀ i, j i ∈ Ef) →
        (N : ℝ) ≤ exp (KS * M) →
      ∀ Q : ℕ, 0 < Q → Real.log Q ≤ C * H →
      ∀ R₀ : MvPolynomial (Fin s ⊕ Fin r) E, R₀ ≠ 0 →
      ∀ (m b : ℕ) (Vbox : (Fin m → Fin (b + 1)) → MvPolynomial (Fin s ⊕ Fin r) E) (Yb : ℝ),
        Function.Injective Vbox → (∀ z, ‖MvPolynomial.eval₂Hom φ ξ (Vbox z)‖ ≤ Yb) →
        2 * Yb ≤ exp (K₃ * H) →
      ∀ (t u u' : ℕ) (c₁ Xd ℓ ε Kd : ℝ), 1 ≤ t → t ≤ d → u' ≤ u →
        (m : ℝ) = Module.finrank ℚ E * ((t + 2 * d - u').choose t : ℝ) →
        (C + 2) * H ≤ Real.log (b + 1 : ℝ) →
        0 < ρ * c₁ * Xd → c₁ * (H / G) * Xd ≤ N →
        4 * Module.finrank ℚ E * (C + 2) * ((u : ℝ) * (3 * d : ℝ) ^ (t - 1)) ≤ ρ * c₁ * Xd →
        Kd = 8 * Module.finrank ℚ E * ((t + 2 * d).choose t : ℝ) / (ρ * c₁ * Xd) → Kd * ℓ ≤ H →
        8 * Module.finrank ℚ E * ((t + 2 * d).choose t : ℝ) * ε ≤ ρ * c₁ * Xd →
        Real.log ((univ.image (fun z : (Fin N → Fin (⌊exp (ρ * G)⌋₊ + 1)) × (Fin m → Fin (b + 1)) =>
          psiMap Q α τy τf j ν μ (I4Contacto.boxVec N ⌊exp (ρ * G)⌋₊ z.1) - R₀ * Vbox z.2)).card : ℝ) ≤
          Module.finrank ℚ E * ((C + 2) * H + (ℓ + ε * H)) * ((t + 2 * d).choose t : ℝ) →
        exp (-(C₂ * H)) ≤ ‖MvPolynomial.eval₂Hom φ ξ R₀‖ ∧
          max 0 (Real.log ‖MvPolynomial.eval₂Hom φ ξ R₀‖⁻¹) ≤ C₂ * H := by
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := thintransfer_count φ liou α haα hint (s := s) (r := r)
    (d := d) (c := c) hρ hη hη1 hCα choice hlamα hC hJ hKS hKT hKR hK₃
  refine ⟨H₀, C₂, hH₀, hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 Gn hGn Ef A Cl k' q R J0 hCl hpw hJ0 hrange hRlog y fo QT hT B hQT
    hQTlog hT1 hTle hB1 hBle hyD hfD hyP hfP hyS hfS τy τf ξ hyv hfv N j ν μ hli hjE
  obtain ⟨hpack, _⟩ := pf_props (R := R) hCl hpw
  have hL : 2 * d ≤ (k' + 2) * d := Nat.mul_le_mul (by omega) le_rfl
  exact main H M G hH hM hG1 hG2 Gn hGn (pfSet Ef A ((k' + 2) * d) R) R J0 hpack hJ0 hrange hRlog
    y fo QT hT B hQT hQTlog hT1 hTle hB1 hBle hyD hfD hyP hfP τy τf ξ hyv hfv N j ν μ hli
    (fun i => col_supp Ef A hL y fo hyS hfS (j i) (hjE i) (ν i) (μ i))

end

end CandidateI.Thin.Arith
