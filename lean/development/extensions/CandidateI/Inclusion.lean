import CandidateI.TwoForms

/-!
# Proposition `diffspan` as an inclusion, and `twoforms` (iv) ⇒ (i)

Printed statement (Article I, Proposition `diffspan`): for `fᵢ` satisfying
equations `Pᵢ(V) fᵢ = Rᵢ` as in Theorem A, with normal forms written in a common
alphabet `S`, the least common multiple `Δ` (normalized by `Δ(0) = 1`) of the
reduced denominators of all entries of the symbols satisfies
`supp Δ ⊂ L(P₁) + ⋯ + L(Pₜ)`.

Here the normal forms are arbitrary: any rows `A i` in `RowRing S` with
`fᵢ = F_{A i}` (`I4Base.Operators.action`), any reduced presentations
`den · A i j = num` with `den(0) ≠ 0`, and `Δ` given by the universal property of
the least common multiple. The right-hand sides need only be rational. The proof
is the printed one: Lemma `ratcriterion` (`I4Base.Operators.actionCriterion`)
makes `Pᵢ A i` a polynomial vector, so each reduced denominator divides `Pᵢ`
(`BetaI.Symbols.clears_iff`), `Δ` divides `∏ᵢ Pᵢ`, and Lemma `width`
(`CandidateI.Width.mem_diffSpace_of_dvd`) gives the inclusion.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Contacto.Angles Finset MvPolynomial
open scoped Classical

namespace CandidateI.Inclusion
noncomputable section

variable {S : Alphabet}

/-- Lemma `ratcriterion` for one row: if `P(V) F_B` is rational and the entries
of `B` have presentations with `den(0) ≠ 0`, then `P B` is a polynomial vector. -/
theorem polynomial_of_rational {L : Labels} (hs : PrimeSet S) (B : L → RowRing S)
    (den num : L → MvPolynomial S K) (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (h0 : ∀ j, constantCoeff (den j) ≠ 0) (P : MvPolynomial S K)
    (rat : applyOp S P (I4Base.Operators.action hs B) ∈ rational) (j : L) :
    ∃ b : MvPolynomial S K, (P : RowRing S) * B j = b := by
  rw [TwoForms.applyOp_action] at rat
  have crit := (I4Base.Operators.actionCriterion hs
    (fun _ : Unit => fun j => (P : RowRing S) * B j)
    (fun _ j => TwoForms.regular_mul (eq j) (h0 j) _) (fun _ => 1)).mp (by simpa using rat) j
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at crit
  obtain ⟨b, hb⟩ := I4Base.Operators.mem_polynomialRows.mp crit
  exact ⟨b, hb.symm⟩

/-- **Proposition `diffspan`, as printed (inclusion).** For any normal forms
`A i` in the alphabet `S` with reduced presentations `den · A i j = num`,
`den(0) ≠ 0`, of series `F_{A i}` satisfying `Pᵢ(V) F_{A i} ∈ K(z)` with
`Pᵢ ≠ 0`, every reduced denominator divides `Pᵢ`, and every exponent of every
`Δ` with `Δ(0) ≠ 0` dividing all common multiples of the denominators (the
normalized least common multiple) lies in `L(P₁) + ⋯ + L(Pₜ)`. -/
theorem diffspan {I : Type} [Fintype I] {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    (rat : ∀ i, applyOp S (P i) (I4Base.Operators.action hs (A i)) ∈ rational) :
    (∀ i j, den i j ∣ P i) ∧
      ∀ Δ : MvPolynomial S K, constantCoeff Δ ≠ 0 → (∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M) →
        ∀ e ∈ Δ.support, Width.vec e ∈ Width.diffSpace P := by
  have dv : ∀ i j, den i j ∣ P i := fun i j =>
    (BetaI.Symbols.clears_iff (eq i j) (red i j)).mp
      (polynomial_of_rational hs (A i) (den i) (num i) (eq i) (h0 i) (P i) (rat i) j)
  refine ⟨dv, fun Δ hΔ min e he => ?_⟩
  have dprod : Δ ∣ ∏ i, P i :=
    min _ fun i j => (dv i j).trans (Finset.dvd_prod_of_mem P (mem_univ i))
  exact Width.mem_diffSpace_of_dvd P hP dprod hΔ he

/-- **Proposition `twoforms`, (iv) ⇒ (i)**, for the given normal forms: if the
`F_{A i}` satisfy equations `Pᵢ(V) F_{A i} ∈ K(z)` whose exponent differences span
at most two dimensions (condition (1) of Theorem A), then
`dim span supp Δ ≤ 2`. -/
theorem dim_of_equations {I : Type} [Fintype I] {L : Labels} (hs : PrimeSet S)
    (A : I → L → RowRing S) (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    {Δ : MvPolynomial S K} (hΔ : constantCoeff Δ ≠ 0)
    (min : ∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    (rat : ∀ i, applyOp S (P i) (I4Base.Operators.action hs (A i)) ∈ rational) :
    BetaI.Bridge.dim Δ.support ≤ Module.finrank ℚ (Width.diffSpace P) := by
  have incl := (diffspan hs A den num eq red h0 P hP rat).2 Δ hΔ min
  apply Submodule.finrank_mono
  change Submodule.span ℚ (Width.vec '' (Δ.support : Set (Expn S))) ≤ _
  rw [Submodule.span_le]
  rintro w ⟨b, hb, rfl⟩
  exact incl b hb

end
end CandidateI.Inclusion
