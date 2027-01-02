import CandidateI.Thin.ConsBase
import CandidateI.PowersCases

/-!
# Corollary `firstpowers` (Corollary 16.2), third case, from Theorem `thin`

Article I, `papers/I/grids.tex`, Corollary `firstpowers`, third case of `grid:convex`: the symbol `B`
satisfies the hypothesis of Theorem `thin` (finite trace at a prime `p`). The premise
`ThinDilatesInterface` of `CandidateI.PowersCases.firstpowers_thin` (the conclusion of Theorem
`thin` for every list of dilates `V_n F_B`, `n ∈ T ⊆ [1, N]`) is derived here from
`Theorem92AC` (assertions (a), (c) of Theorem `thin`): the dilates are `F` of the shifted symbols
`X^{u_n} B`, which are regular, and their support is `n · 𝒮(B)`, so by Lemma `thininv`(b) their
trace at `p` lies in that of `B` (`Cons.trace_sub_of_mul`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI MvPolynomial CandidateI.Powers
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

/-- **The premise of `firstpowers_thin`, from Theorem `thin`.** -/
theorem thinDilates_of_thin (thin : CandidateI.Thin.Final.Theorem92AC) {S : Alphabet}
    (hs : PrimeSet S) {Λ : Labels} (B : Λ → RowRing S) (reg : ∀ j, RegularOperator S (B j))
    {p : ℕ} (hp : p.Prime) (fin : (CandidateI.Thin.Final.trace (fun _ : Unit => B) p).Finite)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PowersCases.ThinDilatesInterface φ α (action hs B) N := by
  intro T hT
  obtain ⟨u, hu⟩ := exists_labels hs sub
  have huT : ∀ n ∈ T, index S (u n) = n := fun n hn => hu n (hT hn)
  let A : ↥T → Λ → RowRing S := fun n => PowerBasis.shift B u n.val
  have regA : ∀ n j, RegularOperator S (A n j) := by
    intro n j
    obtain ⟨Nj, Dj, h1, h2⟩ := reg j
    refine ⟨PowerBasis.term (u n.val) * Nj, Dj, h1, ?_⟩
    show (Dj : RowRing S) * ((PowerBasis.term (u n.val) : RowRing S) * B j) = _
    rw [mul_left_comm, h2, MvPolynomial.coe_mul]
  have hsupp : ∀ t ∈ CandidateI.Thin.Final.listSupport A,
      ∃ s ∈ CandidateI.Thin.Final.listSupport (fun _ : Unit => B), ∃ f ∈ T, t = s * f := by
    rintro t ⟨n, j, a, h, rfl⟩
    have h' : MvPowerSeries.coeff a ((PowerBasis.term (u n.val) : RowRing S) * B j) ≠ 0 := h
    rw [PowerBasis.term, MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial_mul] at h'
    split_ifs at h' with hle
    · refine ⟨index S (a - u n.val), ⟨(), j, a - u n.val, ?_, rfl⟩, n.val, n.2, ?_⟩
      · intro h0
        apply h'
        have h0' : MvPowerSeries.coeff (a - u n.val) (B j) = 0 := h0
        rw [h0', mul_zero]
      · calc index S a = index S (a - u n.val + u n.val) := by rw [tsub_add_cancel_of_le hle]
          _ = index S (a - u n.val) * index S (u n.val) := indexAdd _ _
          _ = index S (a - u n.val) * n.val := by rw [huT n.val n.2]
    · exact absurd rfl h'
  have finA : (CandidateI.Thin.Final.trace A p).Finite := by
    refine fin.subset (trace_sub_of_mul hs (fun f hf => ?_) hsupp p)
    have := (mem_Icc.mp (hT hf)).1
    omega
  obtain ⟨hA, -⟩ := thin S hs Λ ↥T A regA p hp finA E v φ α nz lt
    (values51 φ α fun n => action hs (A n))
    (fun n => CandidateI.Thin.Final.values_exist hs A regA φ lt n)
  have hR := rankAndIdeal_of_partA hs A regA φ α _ hA
  have e : (fun n : ↥T => action hs (A n)) = fun n => ArticleI.V n.val (action hs B) :=
    funext fun n => PowerBasis.shiftEq hs B u n.val (huT n.val n.2)
  rw [e] at hR
  exact hR

/-- **Corollary `firstpowers`, third case of `grid:convex`, from Theorem `thin`**: `B` has finite
trace at a prime `p`; at every place `v` of a number field with `|α|_v < 1`, `α ≠ 0`. -/
theorem firstpowers_of_thin (thin : CandidateI.Thin.Final.Theorem92AC) {S : Alphabet}
    {Λ : Labels} (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S)
    {p : ℕ} (hp : p.Prime) (fin : (CandidateI.Thin.Final.trace (fun _ : Unit => B) p).Finite)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PowerBasis.degreeAt φ (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) =
        ((N - N / index S a : ℕ) : Cardinal) ∧
      (letI := φ.toAlgebra
      AlgebraicIndependent K
          (fun n : ↥(FirstPowers.kept N (index S a)) => powVal φ α (action hs B) n.val) ∧
        IsTranscendenceBasis K (fun n : ↥(FirstPowers.kept N (index S a)) =>
          (⟨powVal φ α (action hs B) n.val, IntermediateField.subset_adjoin K _
            ⟨⟨n.val, (Finset.mem_sdiff.mp n.2).1⟩, rfl⟩⟩ :
            IntermediateField.adjoin K
              (Set.range fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val)))) ∧
      (letI := φ.toAlgebra
      ∃ k : ℕ → K,
        RingHom.ker (aeval (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) :
            MvPolynomial ↥(Icc 1 N) K →ₐ[K] I4Descenso.evaluationField v).toRingHom =
          Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)}) := by
  have reg : ∀ j, RegularOperator S (B j) := fun j => by
    obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
    exact ⟨w, P, unit, hw⟩
  exact PowersCases.firstpowers_thin hs B den num eq red P lcm unit a ha pa N sub φ lt
    (thinDilates_of_thin thin hs B reg hp fin N sub v φ nz lt)

end
end CandidateI.Thin.Cons
