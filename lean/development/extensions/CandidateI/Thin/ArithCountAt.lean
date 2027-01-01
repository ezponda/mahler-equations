import CandidateI.Thin.FinalShape
import CandidateI.Thin.ArithBox

/-!
# `CountAt` from the box count and a bound for the coefficient houses

Article I-R9, proof of Lemma `thintransfer`, first condition of Lemma `shortmultiple` ("as in
the construction step of the proof of Lemma `transfer`"). `countAt_of_house` proves LA's
`CountAt` (`FinalShape.lean`) from

* the integer `Q`, `log Q ≤ CH`;
* for every nonconstant integral `R₀` of degree `≤ u`, the box of cofactors (`m`, `b`, `Vbox`
  injective, the bound `Y_b` of its values at `ξ`, `m = e binom(t+2d-deg R₀, t)`,
  `(C+2)H ≤ log(b+1)`), and one `X` with `log(2cX+1) ≤ (C+2)H + ℓ(R₀) + εH` bounding the
  houses of the coefficients of all values `Ψ(P) - R₀ V` (total degree `≤ 2d`, integral
  coefficients);

`c` is the constant of the integral basis of `E` (`box_log_le`). What remains for `CountAt`
from bounds on `τ` is exactly that list: the construction of the box and the house bounds of
the coefficients of `Ψ(P)` and of `R₀ V`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

namespace CandidateI.Thin.Final
noncomputable section

/-- **`CountAt` from the box count.** -/
theorem countAt_of_house (E : IntermediateField ℚ K) [NumberField E] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
      (B : Fin a ⊕ Fin r → L → RowRing S) {F : Type} [NormedField F] (φ : K →+* F) (α : K)
      (αE : E) (d u : ℕ) (C ρ ε K₃ : ℝ) (H : ℕ) (τy : Fin a → E) (τf : Fin r → E),
      (∃ Q : ℕ, 0 < Q ∧ Real.log Q ≤ C * H ∧
        ∀ R₀ : MvPolynomial (Fin a ⊕ Fin r) (𝓞 E), 0 < R₀.totalDegree → R₀.totalDegree ≤ u →
          ∃ (m b : ℕ) (Vbox : (Fin m → Fin (b + 1)) → MvPolynomial (Fin a ⊕ Fin r) E)
            (Yb X : ℝ),
            Function.Injective Vbox ∧
            (∀ z, ‖MvPolynomial.eval₂Hom (resE φ E) (valXi hs B φ α) (Vbox z)‖ ≤ Yb) ∧
            2 * Yb ≤ Real.exp (K₃ * H) ∧
            (m : ℝ) = Module.finrank ℚ E *
              ((a + r + 2 * d - R₀.totalDegree).choose (a + r) : ℝ) ∧
            (C + 2) * H ≤ Real.log (b + 1 : ℝ) ∧
            0 ≤ X ∧ Real.log (2 * c * X + 1) ≤ (C + 2) * H + (ell R₀ + ε * H) ∧
            ∀ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) → ∀ (N : ℕ)
              (sel : Fin N → (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d)),
              Function.Injective (fun i => ((sel i).1, (sel i).2.2)) →
              ∀ f ∈ univ.image (fun z : (Fin N → Fin (⌊Real.exp (ρ * scaleG H)⌋₊ + 1)) ×
                  (Fin m → Fin (b + 1)) =>
                psiMap Q αE τy τf (fun i => ((sel i).1.1 : ℕ)) (fun i => (sel i).1.2)
                  (fun i => (sel i).2.2) (I4Contacto.boxVec N ⌊Real.exp (ρ * scaleG H)⌋₊ z.1) -
                  MvPolynomial.map (algebraMap (𝓞 E) E) R₀ * Vbox z.2),
                f.totalDegree ≤ 2 * d ∧ ∀ mm, IsIntegral ℤ (f.coeff mm) ∧ house (f.coeff mm) ≤ X) →
      CountAt hs B φ α E αE d u C ρ ε K₃ H τy τf := by
  obtain ⟨c, hc0, hbox⟩ := box_log_le E
  refine ⟨c, hc0, ?_⟩
  intro S hs L a r B F _ φ α αE d u C ρ ε K₃ H τy τf ⟨Q, hQ0, hQ, hR⟩
  refine ⟨Q, hQ0, hQ, fun R₀ hdeg hdegu => ?_⟩
  obtain ⟨m, b, Vbox, Yb, X, hinj, hYb, hYb2, hm, hb, hX0, hXlog, hcoef⟩ := hR R₀ hdeg hdegu
  refine ⟨m, b, Vbox, Yb, hinj, hYb, hYb2, hm, hb, fun Ef hEf N sel hsel => ?_⟩
  have h1 := hbox (2 * d) X hX0 _ (hcoef Ef hEf N sel hsel)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    ← Nat.choose_symm_add] at h1
  refine h1.trans ?_
  have he : (0 : ℝ) ≤ Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ) := by
    positivity
  calc (Module.finrank ℚ E : ℝ) * ((a + r + 2 * d).choose (a + r) : ℝ) *
        Real.log (2 * c * X + 1)
      ≤ (Module.finrank ℚ E : ℝ) * ((a + r + 2 * d).choose (a + r) : ℝ) *
          ((C + 2) * H + (ell R₀ + ε * H)) := mul_le_mul_of_nonneg_left hXlog he
    _ = _ := by ring

end
end CandidateI.Thin.Final
