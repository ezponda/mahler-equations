import AppendixA.Cut.Core

/-!
# Run 192 · `A152.CutStatement` without Kollár

`arcVal C`: `Ω = \overline{Frac C[[z]]}` with a valuation subring dominating `C[[z]]`
(Chevalley, `IsLocalRing.exists_factor_valuationRing`; precision P1 of round 188).

`cut`: the statement of `A158.cut` without its Kollár premise. The ambient case `X = ⊥` is
the factorization argument of `A158.cut`; otherwise `cut_core`, with dimension and degree
from `A158.section_dim_deg` and `w ≤ HT·μ ≤ nHT·μ`.
-/

noncomputable section

namespace A192

open MvPolynomial A152 A158 A186 PowerSeries

universe u v

section Field

variable (C : Type u) [Field C]

/-- The field of the arc. -/
abbrev Om := AlgebraicClosure (FractionRing (PowerSeries C))

theorem exists_arcVal : Nonempty (ArcVal C (Om C)) := by
  set ι : PowerSeries C →ₐ[C] Om C := IsScalarTower.toAlgHom C (PowerSeries C) (Om C) with hι
  have hinj : Function.Injective ι := by
    have h1 : Function.Injective (algebraMap (PowerSeries C) (FractionRing (PowerSeries C))) :=
      IsFractionRing.injective _ _
    have h2 := (algebraMap (FractionRing (PowerSeries C)) (Om C)).injective
    have : (ι : PowerSeries C → Om C) =
        (algebraMap (FractionRing (PowerSeries C)) (Om C)) ∘
          (algebraMap (PowerSeries C) (FractionRing (PowerSeries C))) := by
      funext f
      simp [hι, IsScalarTower.algebraMap_apply (PowerSeries C) (FractionRing (PowerSeries C))
        (Om C)]
    rw [this]; exact h2.comp h1
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι : PowerSeries C →+* Om C)
  have hle : ∀ f, V.valuation (ι f) ≤ 1 := fun f => (V.valuation_le_one_iff _).mpr (hV f)
  refine ⟨⟨V, ι, hinj, hle, fun f hf => ?_, ?_⟩⟩
  · obtain ⟨g, hg⟩ := hf.exists_right_inv
    have h1 : V.valuation (ι f) * V.valuation (ι g) = 1 := by
      rw [← map_mul, ← map_mul, hg, map_one, map_one]
    by_contra hne
    have hlt : V.valuation (ι f) < 1 := lt_of_le_of_ne (hle f) hne
    have : V.valuation (ι f) * V.valuation (ι g) < 1 :=
      mul_lt_one_of_lt_of_le hlt (hle g)
    exact absurd h1 (ne_of_lt this)
  · set φ := (ι : PowerSeries C →+* Om C).codRestrict V.toSubring hV
    have hXn : ¬IsUnit (φ PowerSeries.X) := by
      intro h
      have := (isUnit_of_map_unit φ _ h)
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at this
      exact not_isUnit_zero this
    have hm : φ PowerSeries.X ∈ IsLocalRing.maximalIdeal V := hXn
    exact (V.valuation_lt_one_iff _).mp hm

end Field

variable {C : Type u} [Field C] [IsAlgClosed C] {σ : Type v} [Fintype σ]

/-- **The cut lemma without Kollár.** -/
theorem cut (arc : σ → PowerSeries C) (X : Ideal (MvPolynomial σ C))
    (Q : MvPolynomial σ C) (H T w : ℕ) (hX : X.IsPrime) (hH : deg X = H) (hQ : Q ∉ X)
    (hT : Q.totalDegree ≤ T) (hw : 0 < w) (hμ : (w : ℕ∞) ≤ mu arc X)
    (hν : (w : ℕ∞) ≤ nu arc Q) :
    ∃ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes,
      dim X' + 1 = dim X ∧ deg X' ≤ H * T ∧
      (w : ℕ∞) ≤ ((Fintype.card σ * H * T : ℕ) : ℕ∞) * mu arc X' ∧
      (X = ⊥ → (w : ℕ∞) ≤ (T : ℕ∞) * mu arc X') := by
  by_cases hX0 : X = ⊥
  · subst hX0
    have hH1 : H = 1 := by exact_mod_cast hH.symm.trans deg_bot
    subst hH1
    have hQ0 : Q ≠ 0 := fun h => hQ (h ▸ Submodule.zero_mem _)
    obtain ⟨F, hFp, hFQ, hFw⟩ := exists_factor arc hQ0 hT hw hν
    have hle : (⊥ : Ideal (MvPolynomial σ C)) ⊔ Ideal.span {Q} ≤ Ideal.span {F} := by
      rw [bot_sup_eq, Ideal.span_singleton_le_span_singleton]; exact hFQ
    have hFprime : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hFp.ne_zero).2 hFp
    obtain ⟨X', hX', hX'F⟩ := Ideal.exists_minimalPrimes_le hle
    obtain ⟨hdim, hdeg⟩ := section_dim_deg hX hQ hT hX'
    have hμ' : (w : ℕ∞) ≤ (T : ℕ∞) * mu arc X' :=
      hFw.trans (by gcongr; rw [← mu_span_singleton arc F]; exact mu_anti arc hX'F)
    refine ⟨X', hX', hdim, by simpa [deg_bot] using hdeg, ?_, fun _ => hμ'⟩
    have hc := card_pos_of_dim hdim
    have hTT : T ≤ Fintype.card σ * 1 * T := by nlinarith
    exact hμ'.trans (by gcongr)
  · obtain ⟨A⟩ := exists_arcVal C
    obtain ⟨X', hX', hX'μ⟩ := cut_core A arc X Q H T w hX hH hQ hT hw hμ hν
    obtain ⟨hdim, hdeg⟩ := section_dim_deg hX hQ hT hX'
    refine ⟨X', hX', hdim, by rw [mul_comm, ← hH]; exact hdeg, ?_, fun h => absurd h hX0⟩
    -- `n ≥ 1`
    have hn : 1 ≤ Fintype.card σ := by
      haveI : (⊥ : Ideal (MvPolynomial σ C)).IsPrime := Ideal.isPrime_bot
      have h1 := dim_succ_le_of_lt (bot_lt_iff_ne_bot.mpr hX0)
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ C ⧸ X) := by
        haveI : Nontrivial (MvPolynomial σ C ⧸ X) := Ideal.Quotient.nontrivial_iff.mpr hX.ne_top
        exact ringKrullDim_nonneg_of_nontrivial
      have h2 := (add_le_add h0 (le_refl 1)).trans h1
      have h3 : ringKrullDim (MvPolynomial σ C ⧸ (⊥ : Ideal (MvPolynomial σ C))) =
          (Fintype.card σ : WithBot ℕ∞) := by
        have := dim_bot (C := C) (σ := σ)
        rw [Nat.card_eq_fintype_card] at this
        exact this
      rw [h3, zero_add] at h2
      by_contra hc
      push Not at hc
      have : Fintype.card σ = 0 := by omega
      rw [this] at h2
      norm_num at h2
    have hHT : H * T ≤ Fintype.card σ * H * T :=
      calc H * T ≤ Fintype.card σ * (H * T) := Nat.le_mul_of_pos_left _ hn
        _ = Fintype.card σ * H * T := by ring
    exact hX'μ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hHT) zero_le)

/-- **`A152.CutStatement` without Kollár.** -/
theorem cutStatement : CutStatement C σ :=
  fun arc X Q H T w hX hH hQ hT hw hμ hν => cut arc X Q H T w hX hH hQ hT hw hμ hν

end A192
