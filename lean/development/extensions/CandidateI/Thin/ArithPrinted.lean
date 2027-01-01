import CandidateI.Thin.ArithCount2

/-!
# Lemma `thintransfer` (Article I-R9), arithmetic half, assembled up to the first count

`thintransfer_count`: for every scale `H ≥ H_0` and every nonzero `R_0 ∈ E[Y]`, from
* the packets of `𝒫` (`hpack`, Lemma `thinpack`(i), `D = ηG/50`), the range, `J₀ ≤ JH`;
* the tails `y°`, `f°` with their prefix bounds through degree `R` and their growth at the place,
  the evaluated prefix `τ = (τ_y, τ_f) ∈ E^{s+r}` and the value relation `ξ - τ = (y°, f°)(α)`;
* `R_d = N` chosen columns `z^{j_i} ynu(y°, ν_i) fmu(f°, μ_i)` with independent observations
  `ob (pk 𝒫 G J₀) α` (LT2), supported on `𝒫` below `R`, and the rank bound in the form of
  `thinrank_printed`: `c_1 (H/G) d^{t-r/k} ≤ R_d` (`Xd = d^{t-r/k}`);
* the truncation integer `Q` (`log Q ≤ CH`, `trunc_printed`), the box of cofactors `V` (an
  injective map from `[0,b]^m`, `m = e binom(t+2d-u',t)`, `(C+2)H ≤ log(b+1)`, whose values at
  `ξ` are `≤ Y_b`, `2Y_b ≤ e^{K_3 H}`);
* the choices of `d` and `K_d` (`choice'`, `hKd`, `scale` = `H ≥ K_d ℓ(R_0)`, `err`);
* the first condition of Lemma `shortmultiple` (`first`: the count of the values
  `Ψ(P) - R_0 V`, printed "as in the construction step of the proof of Lemma `transfer`"),
it gives `|R_0(ξ)|_v ≥ e^{-C_2 H}`, with `H_0`, `C_2` depending on the constants only.
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff X)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

/-- **Lemma `thintransfer`, arithmetic half, assembled up to the first count of
`shortmultiple`.** -/
theorem thintransfer_count {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedField F]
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
      ∀ (τy : Fin s → E) (τf : Fin r → E) (ξ : Fin s ⊕ Fin r → F),
        (∀ σ, ξ (Sum.inl σ) - φ (τy σ) = evalA φ α (y σ)) →
        (∀ ρ', ξ (Sum.inr ρ') - φ (τf ρ') = evalA φ α (fo ρ')) →
      ∀ (N : ℕ) (j : Fin N → ℕ) (ν : Fin N → Sym (Option (Fin s)) d) (μ : Fin N → Expo r d),
        LinearIndependent E (fun i => ob (pk Pf G J0) α (X ^ j i * (ynu y (ν i) * fmu fo (μ i)))) →
        (∀ i, ∀ n < R, coeff n (X ^ j i * (ynu y (ν i) * fmu fo (μ i))) ≠ 0 → n ∈ Pf) →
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
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := thintransfer_eval φ liou α haα hint (s := s) (r := r)
    (d := d) (c := c) hρ hη hη1 hCα choice hlamα hC hJ hKS hKT hKR hK₃
  refine ⟨max H₀ (exp 2), C₂, lt_of_lt_of_le hH₀ (le_max_left _ _), hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 Gn hGn Pf R J0 hpack hJ0 hrange hRlog y fo QT hT B hQT hQTlog
    hT1 hTle hB1 hBle hyD hfD hyP hfP τy τf ξ hyv hfv N j ν μ hli hcolsupp hN Q hQ0 hQlog R₀ hR₀
    m b Vbox Yb hinj hYb hYb2 t u u' c₁ Xd ℓ ε Kd ht htd hu hm lb pos rank choice' hKd scale err
    first
  have hH2 : exp 2 ≤ H := (le_max_right _ _).trans hH
  have hHpos : 0 < H := lt_of_lt_of_le (exp_pos 2) hH2
  have hM2 : 2 ≤ M := by
    rw [hM, ← Real.log_exp 2]
    exact Real.log_le_log (exp_pos _) hH2
  have hG0 : 0 ≤ G := by rw [← hGn]; exact Nat.cast_nonneg _
  have hGpos : 0 < G := by nlinarith
  -- the counting step with the cofactor
  have he : (0 : ℝ) ≤ Module.finrank ℚ E := Nat.cast_nonneg _
  have hrank : c₁ * H * Xd ≤ G * N := by
    have h1 : c₁ * (H / G) * Xd = c₁ * H * Xd / G := by ring
    rw [h1, div_le_iff₀ hGpos] at rank
    linarith
  obtain ⟨la, ha⟩ := floor_exp (ρ * G)
  have big : Module.finrank ℚ E * ((C + 2) * H + (ℓ + ε * H)) * ((t + 2 * d).choose t : ℝ) <
      N * (ρ * G) + m * ((C + 2) * H) := by
    rw [hm]
    have := count_margin he (by linarith) hHpos hρ pos hrank choice'
      (conditions_le ht htd hu) hKd scale err
    linarith
  obtain ⟨v, hv0, hvb, z₁, z₂, hdiv⟩ := shortMultiple_cof R₀ hR₀ (psiMap Q α τy τf j ν μ) Vbox hinj
    la lb big first
  -- the series `U`
  set col : Fin N → E⟦X⟧ := fun i => X ^ j i * (ynu y (ν i) * fmu fo (μ i))
  set U : E⟦X⟧ := ∑ i, (v i : E) • col i
  have hob : ob (pk Pf G J0) α U ≠ 0 := ob_sum_ne_zero _ α col hli hv0
  have hsupp : ∀ n < R, coeff n U ≠ 0 → n ∈ Pf := supp_sum col v Pf hcolsupp
  have hvb' : ∀ p ∈ (univ : Finset (Fin N)), |(v p : ℝ)| ≤ exp (ρ * G) := by
    intro p _
    have h1 : |v p| ≤ (⌊exp (ρ * G)⌋₊ : ℤ) := hvb p
    have h2 : |(v p : ℝ)| ≤ (⌊exp (ρ * G)⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  have hScard : ((univ : Finset (Fin N)).card : ℝ) ≤ exp (KS * M) := by
    rw [card_univ, Fintype.card_fin]
    exact hN
  -- the identity at `ξ`
  have hid : (Q : F) * ∑ p ∈ (univ : Finset (Fin N)), (v p : F) *
      colVal (φ α) (fun σ => ξ (Sum.inl σ) - φ (τy σ)) (fun ρ' => ξ (Sum.inr ρ') - φ (τf ρ'))
        (j p) (ν p) (μ p) =
      MvPolynomial.eval₂Hom φ ξ R₀ * MvPolynomial.eval₂Hom φ ξ (Vbox z₁ - Vbox z₂) := by
    rw [← eval_psiMap φ ξ Q α τy τf j ν μ v, hdiv, map_mul]
  have hV : ‖MvPolynomial.eval₂Hom φ ξ (Vbox z₁ - Vbox z₂)‖ ≤ exp (K₃ * H) := by
    rw [map_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith [hYb z₁, hYb z₂]
  exact main H M G ((le_max_left _ _).trans hH) hM hG1 hG2 Gn hGn Pf R J0 hpack hJ0 hrange hRlog
    y fo QT hT B hQT hQTlog hT1 hTle hB1 hBle hyD hfD hyP hfP univ j ν μ v hScard hvb' U rfl hsupp
    hob (fun σ => ξ (Sum.inl σ) - φ (τy σ)) (fun ρ' => ξ (Sum.inr ρ') - φ (τf ρ')) hyv hfv Q _ _
    hQ0 hQlog hid hV

end

end CandidateI.Thin.Arith
