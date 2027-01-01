import CandidateI.Thin.ArithPrinted2

/-!
# `thintransfer_rank`: the rank bound in the form of `thinrank_printed`

`thintransfer_rank` is `thintransfer_count_lt2` with the chosen columns removed from the data:
the rank bound is the conclusion of LT2's `thinrank_printed` (a lower bound for
`R_d = finrank (span (ob(columns)))`, the columns indexed as in `thinrank_printed`), the proof
chooses `R_d` columns with independent observations (`select_indep`, printed "Choose `R_d`
columns whose observations are independent"), and the first count of `shortmultiple` is a
hypothesis for every such choice.
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff X)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

/-- `finrank (span (range f))` vectors of the family with independent images. -/
theorem select_indep {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} (f : ι → V) :
    ∃ (N : ℕ) (sel : Fin N → ι), N = Module.finrank K (Submodule.span K (Set.range f)) ∧
      LinearIndependent K (f ∘ sel) := by
  obtain ⟨κ, a, _, hsp, hli⟩ := exists_linearIndependent' K f
  have hfin : Finite κ := hli.finite_of_isNoetherian
  obtain ⟨_⟩ := nonempty_fintype κ
  refine ⟨Fintype.card κ, a ∘ (Fintype.equivFin κ).symm, ?_, ?_⟩
  · rw [← hsp, finrank_span_eq_card hli]
  · exact hli.comp _ (Fintype.equivFin κ).symm.injective

/-- **Lemma `thintransfer`, arithmetic half, with the rank bound of `thinrank_printed`.** -/
theorem thintransfer_rank {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedField F]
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
        (Module.finrank E
          (Submodule.span E (Set.range fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
          ob (pk (pfSet Ef A ((k' + 2) * d) R) G J0) α (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2.2)))) : ℝ) ≤ exp (KS * M) →
      ∀ Q : ℕ, 0 < Q → Real.log Q ≤ C * H →
      ∀ R₀ : MvPolynomial (Fin s ⊕ Fin r) E, R₀ ≠ 0 →
      ∀ (m b : ℕ) (Vbox : (Fin m → Fin (b + 1)) → MvPolynomial (Fin s ⊕ Fin r) E) (Yb : ℝ),
        Function.Injective Vbox → (∀ z, ‖MvPolynomial.eval₂Hom φ ξ (Vbox z)‖ ≤ Yb) →
        2 * Yb ≤ exp (K₃ * H) →
      ∀ (t u u' : ℕ) (c₁ Xd ℓ ε Kd : ℝ), 1 ≤ t → t ≤ d → u' ≤ u →
        (m : ℝ) = Module.finrank ℚ E * ((t + 2 * d - u').choose t : ℝ) →
        (C + 2) * H ≤ Real.log (b + 1 : ℝ) →
        0 < ρ * c₁ * Xd →
        c₁ * (H / G) * Xd ≤ Module.finrank E
          (Submodule.span E (Set.range fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
          ob (pk (pfSet Ef A ((k' + 2) * d) R) G J0) α (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2.2)))) →
        4 * Module.finrank ℚ E * (C + 2) * ((u : ℝ) * (3 * d : ℝ) ^ (t - 1)) ≤ ρ * c₁ * Xd →
        Kd = 8 * Module.finrank ℚ E * ((t + 2 * d).choose t : ℝ) / (ρ * c₁ * Xd) → Kd * ℓ ≤ H →
        8 * Module.finrank ℚ E * ((t + 2 * d).choose t : ℝ) * ε ≤ ρ * c₁ * Xd →
        (∀ (N : ℕ) (sel : Fin N → (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d)),
          LinearIndependent E (fun i => ob (pk (pfSet Ef A ((k' + 2) * d) R) G J0) α
            (X ^ ((sel i).1.1 : ℕ) * (ynu y (sel i).1.2 * fmu fo (sel i).2.2))) →
          Real.log ((univ.image (fun z : (Fin N → Fin (⌊exp (ρ * G)⌋₊ + 1)) ×
              (Fin m → Fin (b + 1)) =>
            psiMap Q α τy τf (fun i => ((sel i).1.1 : ℕ)) (fun i => (sel i).1.2)
              (fun i => (sel i).2.2) (I4Contacto.boxVec N ⌊exp (ρ * G)⌋₊ z.1) -
              R₀ * Vbox z.2)).card : ℝ) ≤
          Module.finrank ℚ E * ((C + 2) * H + (ℓ + ε * H)) * ((t + 2 * d).choose t : ℝ)) →
        exp (-(C₂ * H)) ≤ ‖MvPolynomial.eval₂Hom φ ξ R₀‖ ∧
          max 0 (Real.log ‖MvPolynomial.eval₂Hom φ ξ R₀‖⁻¹) ≤ C₂ * H := by
  obtain ⟨H₀, C₂, hH₀, hC₂, main⟩ := thintransfer_count_lt2 φ liou α haα hint (s := s) (r := r)
    (d := d) (c := c) hρ hη hη1 hCα choice hlamα hC hJ hKS hKT hKR hK₃
  refine ⟨H₀, C₂, hH₀, hC₂, ?_⟩
  intro H M G hH hM hG1 hG2 Gn hGn Ef A Cl k' q R J0 hCl hpw hJ0 hrange hRlog y fo QT hT B hQT
    hQTlog hT1 hTle hB1 hBle hyD hfD hyP hfP hyS hfS τy τf ξ hyv hfv hfr Q hQ0 hQlog R₀ hR₀
    m b Vbox Yb hinj hYb hYb2 t u u' c₁ Xd ℓ ε Kd ht htd hu hm lb pos rank choice' hKd scale err
    first
  obtain ⟨N, sel, hNr, hli⟩ := select_indep (K := E)
    (fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
      ob (pk (pfSet Ef A ((k' + 2) * d) R) G J0) α (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2.2)))
  have hNr' : (N : ℝ) = Module.finrank E
      (Submodule.span E (Set.range fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
        ob (pk (pfSet Ef A ((k' + 2) * d) R) G J0) α
          (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2.2)))) := by
    exact_mod_cast hNr
  exact main H M G hH hM hG1 hG2 Gn hGn Ef A Cl k' q R J0 hCl hpw hJ0 hrange hRlog y fo QT hT B
    hQT hQTlog hT1 hTle hB1 hBle hyD hfD hyP hfP hyS hfS τy τf ξ hyv hfv N
    (fun i => ((sel i).1.1 : ℕ)) (fun i => (sel i).1.2) (fun i => (sel i).2.2) hli
    (fun i => (sel i).1.1.2) (by rw [hNr']; exact hfr) Q hQ0 hQlog R₀ hR₀ m b Vbox Yb hinj hYb
    hYb2 t u u' c₁ Xd ℓ ε Kd ht htd hu hm lb pos (by rw [hNr']; exact rank) choice' hKd scale err
    (first N sel hli)

end

end CandidateI.Thin.Arith
