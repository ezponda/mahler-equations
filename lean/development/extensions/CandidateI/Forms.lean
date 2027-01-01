import CandidateI.Directions

/-!
# Proposition `twoforms` of Article I-R9 (equivalent forms of the hypothesis)

The printed Corollary `twodirections` is stated for `Δ`, the least common
multiple, normalized by `Δ(0) = 1`, of the reduced denominators of all entries
of the symbols. This file

* constructs that normalized least common multiple in `K[X_p : p ∈ S]`
  (`exists_lcm`), so that the hypothesis of the printed statement is about an
  object that exists;
* proves (i) ⇔ (ii) of Proposition `twoforms` for it (`span_lcm`);
* proves (iii) ⇒ (i) on the symbol level: a nonzero polynomial in two
  monomials that clears every entry forces `dim span supp Δ ≤ 2`
  (`dim_of_twoMonomials`);
* proves (i) ⇒ (iv): the series of a list in normal form satisfy the
  equations `Δ(V) F_B = F_{ΔB}`, whose exponent differences span
  `span supp Δ` (`equations_of_clearing`);
* derives the symbol-level Corollary `twodirections`
  (`BetaI.Symbols.ofFractions`) from the new Theorem A(1)
  (`CandidateI.A1.atPlace`) through (i) ⇒ (iv) (`twodirections_of_A1`).

In the formal statements the entries of a symbol are row power series
`A i j : RowRing S` together with a presentation `den * A = num`; "reduced"
means `IsRelPrime den num`. Every statement below is about these objects.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Finset MvPolynomial
open scoped Classical

namespace CandidateI.Forms
noncomputable section

variable {S : Alphabet}

/-- The normalized least common multiple of finitely many polynomials with
nonzero constant term: `Δ(0) = 1`, every `D j` divides `Δ`, `Δ` divides every
common multiple, and `Δ` divides `∏ j, D j`. -/
theorem exists_lcm {J : Type} [Fintype J] (D : J → MvPolynomial S K)
    (h0 : ∀ j, constantCoeff (D j) ≠ 0) :
    ∃ Δ : MvPolynomial S K, constantCoeff Δ = 1 ∧ (∀ j, D j ∣ Δ) ∧
      (∀ M, (∀ j, D j ∣ M) → Δ ∣ M) ∧ Δ ∣ ∏ j, D j := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial S K)
  have key (s : Finset J) : ∃ M : MvPolynomial S K, (∀ j ∈ s, D j ∣ M) ∧
      ∀ N, (∀ j ∈ s, D j ∣ N) → M ∣ N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, fun N _ => one_dvd N⟩
    | insert a s _ ih =>
      obtain ⟨M, hM, hmin⟩ := ih
      refine ⟨lcm (D a) M, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact dvd_lcm_left _ _
        · exact (hM j hj).trans (dvd_lcm_right _ _)
      · intro N hN
        exact lcm_dvd (hN a (Finset.mem_insert_self a s))
          (hmin N fun j hj => hN j (Finset.mem_insert_of_mem hj))
  obtain ⟨M, hM, hmin⟩ := key Finset.univ
  have hp : M ∣ ∏ j, D j :=
    hmin _ fun j _ => Finset.dvd_prod_of_mem D (Finset.mem_univ j)
  have c0 : constantCoeff M ≠ 0 := by
    obtain ⟨e, he⟩ := hp
    intro z
    have h := congrArg constantCoeff he
    rw [map_mul, z, zero_mul, map_prod] at h
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => h0 j) h
  let Δ := C (constantCoeff M)⁻¹ * M
  have toM : Δ ∣ M := ⟨C (constantCoeff M), by
    simp only [Δ]
    rw [mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]⟩
  have fromM : M ∣ Δ := dvd_mul_left M _
  refine ⟨Δ, ?_, fun j => (hM j (Finset.mem_univ j)).trans fromM,
    fun N hN => toM.trans (hmin N fun j _ => hN j), toM.trans hp⟩
  simp only [Δ, map_mul, constantCoeff_C]
  exact inv_mul_cancel₀ c0

/-- **Proposition `twoforms`, (i) ⇔ (ii)**: for the normalized least common
multiple `Δ` of the `D j`, `span supp Δ = Σ_j span supp D_j`. -/
theorem span_lcm {J : Type} [Fintype J] (D : J → MvPolynomial S K)
    (h0 : ∀ j, constantCoeff (D j) ≠ 0) {Δ : MvPolynomial S K}
    (hΔ : constantCoeff Δ ≠ 0) (dvd : ∀ j, D j ∣ Δ) (min : ∀ M, (∀ j, D j ∣ M) → Δ ∣ M) :
    Submodule.span ℚ (Width.vec '' (Δ.support : Set (Expn S))) =
      ⨆ j, Submodule.span ℚ (Width.vec '' ((D j).support : Set (Expn S))) :=
  Width.span_support_eq_iSup D h0 hΔ dvd
    (min _ fun j => Finset.dvd_prod_of_mem D (Finset.mem_univ j))

/-- **Proposition `twoforms`, (iii) ⇒ (i)** on the symbol level: if a nonzero
polynomial `R` whose exponents lie in `ℕβ + ℕβ'` makes every entry a
polynomial, then the normalized least common multiple `Δ` of the reduced
denominators satisfies `dim span supp Δ ≤ 2`. (The operator `Q(V_b, V_b')`
acts by such an `R`.) -/
theorem dim_of_twoMonomials {I : Type} {L : ArticleI.Labels} (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    {Δ : MvPolynomial S K} (hΔ : constantCoeff Δ ≠ 0)
    (min : ∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M)
    (R : MvPolynomial S K) (hR : R ≠ 0) (β β' : Expn S)
    (two : ∀ a ∈ R.support, ∃ m n : ℕ, a = m • β + n • β')
    (clears : ∀ i j, ∃ b : MvPolynomial S K, (R : RowRing S) * A i j = b) :
    BetaI.Bridge.dim Δ.support ≤ 2 := by
  have dR : Δ ∣ R := min R fun i j => (BetaI.Symbols.clears_iff (eq i j) (red i j)).mp (clears i j)
  have hd := CandidateI.A1.twoMonomials (I := Unit) (fun _ => R) β β' (fun _ => two)
  refine le_trans (Submodule.finrank_mono ?_) hd
  change Submodule.span ℚ (Width.vec '' (Δ.support : Set (Expn S))) ≤ _
  rw [Submodule.span_le]
  rintro w ⟨b, hb, rfl⟩
  have h := Width.mem_diffSpan_of_dvd hR dR hΔ hb
  exact (le_iSup (fun _ : Unit => Width.diffSpan R) ()) h

/-- **Proposition `twoforms`, (i) ⇒ (iv)**: the series `F_B = action (A i)` of a
list whose entries are cleared by `D`, `D(0) = 1`, satisfy the equations
`D(V) F_B = F_{DB}` of Theorem A, with admissible right-hand sides, and the
exponent differences of these operators span at most `span supp D`. -/
theorem equations_of_clearing {I : Type} {L : ArticleI.Labels} (hs : PrimeSet S)
    (A : I → L → RowRing S) (D : MvPolynomial S K) (unit : constantCoeff D = 1)
    (clears : ∀ i j, ∃ b : MvPolynomial S K, (D : RowRing S) * A i j = b) :
    D ≠ 0 ∧ (∀ i, PowerSeries.constantCoeff (I4Base.Operators.action hs (A i)) = 0) ∧
      (∀ i, AllowedRHS (applyOp S D (I4Base.Operators.action hs (A i)))) ∧
      Module.finrank ℚ (Width.diffSpace fun _ : I => D) ≤ BetaI.Bridge.dim D.support := by
  choose N eq using clears
  have dn : D ≠ 0 := by
    intro e
    rw [e, map_zero] at unit
    exact zero_ne_one unit
  refine ⟨dn, fun i => I4Base.Operators.action_zero hs (A i), fun i => ?_, ?_⟩
  · rw [I4Base.Operators.action_clear hs (A i) D (N i) (eq i)]
    exact expressionAllowed hs (N i)
  · have h0 : constantCoeff D ≠ 0 := by rw [unit]; exact one_ne_zero
    refine Submodule.finrank_mono (iSup_le fun _ => ?_)
    rw [Width.diffSpan_eq_span h0]
    exact le_rfl

/-- The symbol-level Corollary `twodirections` (the statement of
`BetaI.Symbols.ofFractions`, for any normalized common multiple `D` of the
denominators) derived from the new Theorem A(1) `CandidateI.A1.atPlace`
through (i) ⇒ (iv): the operator of every function is `D`. The conclusion also
records the functional degree. -/
theorem twodirections_of_A1 {E I : Type} [Field E] [NumberField E] [Fintype I]
    {L : ArticleI.Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (D : MvPolynomial S K) (unit : constantCoeff D = 1) (div : ∀ i j, den i j ∣ D)
    (hd : BetaI.Bridge.dim D.support ≤ 2) {α : K} (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FaceLocalBound φ (fun i => I4Base.Operators.action hs (A i)) α ∧
      R1.functionalDegree (fun i => I4Base.Operators.action hs (A i)) =
        ↑(classRank fun i => I4Base.Operators.action hs (A i)) := by
  obtain ⟨dn, hz, hr, hdim⟩ := equations_of_clearing hs A D unit
    (fun i j => BetaI.Symbols.clear_of_dvd (eq i j) (div i j))
  exact CandidateI.A1.atPlace hs (fun _ => D) (fun _ => dn) hz hr (hdim.trans hd) v φ nz lt

/-- Corollary `twodirections` as printed: the reduced denominators of all
entries, their normalized least common multiple `Δ`, and the hypothesis
`dim span supp Δ ≤ 2`. Only the common-multiple part of the specification of
`Δ` is used. -/
theorem twodirections {E I : Type} [Field E] [NumberField E] [Fintype I]
    {L : ArticleI.Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (Δ : MvPolynomial S K) (unit : constantCoeff Δ = 1) (div : ∀ i j, den i j ∣ Δ)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Δ.support : Set (Expn S)))) ≤ 2)
    {α : K} (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FaceLocalBound φ (fun i => I4Base.Operators.action hs (A i)) α ∧
      R1.functionalDegree (fun i => I4Base.Operators.action hs (A i)) =
        ↑(classRank fun i => I4Base.Operators.action hs (A i)) :=
  twodirections_of_A1 hs A den num eq Δ unit div hd v φ nz lt

/-- Proposition `orbitcriterion`, the converse step: if `D(0) ≠ 0` and `D`
divides a nonzero `P` whose exponents lie in a subspace `W` (for instance
`W = span ν(𝓜)` and `P ∈ K[X^{ν(m)} : m ∈ 𝓜]`), then the exponents of `D` lie
in `W`. -/
theorem support_le_of_dvd {D P : MvPolynomial S K} (hP : P ≠ 0) (hD : D ∣ P)
    (h0 : constantCoeff D ≠ 0) {W : Submodule ℚ (S → ℚ)}
    (hW : ∀ a ∈ P.support, Width.vec a ∈ W) : ∀ b ∈ D.support, Width.vec b ∈ W :=
  fun _ hb => Width.diffSpan_le hW (Width.mem_diffSpan_of_dvd hP hD h0 hb)

end
end CandidateI.Forms
