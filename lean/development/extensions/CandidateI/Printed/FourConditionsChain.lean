import CandidateI.Enlarge
import CandidateI.Inclusion
import CandidateI.Forms
import CandidateI.FourMonomial
import CandidateI.Printed.FourConditions

/-!
# Remark 8.7 (`fourconditions`): the implications, the first example and the closing sentences

Article I, Section 8 (`local.tex`, lines 347 to 367). For a list `F_{A i}` with entries `num / den` in lowest
terms, `Δ` is the normalized least common multiple of the denominators, and `P_i(V) F_{A i} ∈ K(z)`,
`P_i ≠ 0`. The conditions are
(a) `FourExamples.AtMostTwo P`; (b) `dim FourExamples.spanSupp P ≤ 2`; (c) `dim Width.diffSpace P ≤ 2`, that
is condition (1) of Theorem A; (d) `BetaI.Bridge.dim Δ.support ≤ 2`, the hypothesis of Corollary 8.5.

* `chain`: (a) ⇒ (b) ⇒ (c) ⇒ (d);
* `first_example`: `1 - X_p - X_q X_r` satisfies (b) but not (a); the other two examples, which show that the
  remaining implications cannot be reversed, are in `CandidateI.Printed.FourConditions`;
* `b_iff_c`: (b) and (c) coincide when every `P_i(0) ≠ 0`;
* `c_invariant`: (c) does not change under multiplication by monomials nor under enlarging the alphabet;
* `d_of_span`: `Δ`, hence (d), depends only on the space spanned by the classes, whatever the presentations
  of the entries;
* `d_iff_equations`: (d) holds exactly when (c) holds for some system of equations satisfied by the list.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators MvPolynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FourConditions

variable {S : Alphabet}

/-- (b) and (c) coincide when every `P_i(0) ≠ 0`: the two spaces are equal. -/
theorem b_iff_c {σ k I : Type} [Field k] (P : I → MvPolynomial σ k)
    (h0 : ∀ i, constantCoeff (P i) ≠ 0) : FourExamples.spanSupp P = Width.diffSpace P := by
  rw [FourExamples.spanSupp, Submodule.span_iUnion, Width.diffSpace]
  exact iSup_congr fun i => (Width.diffSpan_eq_span (h0 i)).symm

/-- (c) is unchanged when the equations are multiplied by monomials, and when the alphabet is enlarged. -/
theorem c_invariant {σ τ k I : Type} [Field k] (P : I → MvPolynomial σ k) (s : I → σ →₀ ℕ)
    {ι : σ → τ} (hι : Function.Injective ι) :
    Module.finrank ℚ (Width.diffSpace fun i => monomial (s i) (1 : k) * P i) =
        Module.finrank ℚ (Width.diffSpace P) ∧
      Module.finrank ℚ (Width.diffSpace fun i => rename ι (P i)) =
        Module.finrank ℚ (Width.diffSpace P) :=
  ⟨by rw [FourExamples.diffSpace_monomial_mul s (c := fun _ => 1) (fun _ => one_ne_zero) P],
    Enlarge.finrank_diffSpace_rename_eq hι P⟩

section List

variable {I : Type} [Fintype I] {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
  (den num : I → L → MvPolynomial S K) (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
  (red : ∀ i j, IsRelPrime (den i j) (num i j)) (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
  {Δ : MvPolynomial S K} (unit : constantCoeff Δ = 1)
  (lcm : ∀ C : MvPolynomial S K, (∀ i j, den i j ∣ C) ↔ Δ ∣ C)

include eq red h0 unit lcm in
/-- **Remark 8.7, the implications** (a) ⇒ (b) ⇒ (c) ⇒ (d), for any equations `P_i(V) F_{A i} ∈ K(z)`,
`P_i ≠ 0`. Uses: none. -/
theorem chain (P : I → MvPolynomial S K) (nz : ∀ i, P i ≠ 0)
    (rat : ∀ i, applyOp S (P i) (action hs (A i)) ∈ rational) :
    (FourExamples.AtMostTwo P → Module.finrank ℚ (FourExamples.spanSupp P) ≤ 2) ∧
    (Module.finrank ℚ (FourExamples.spanSupp P) ≤ 2 → Module.finrank ℚ (Width.diffSpace P) ≤ 2) ∧
    (Module.finrank ℚ (Width.diffSpace P) ≤ 2 → BetaI.Bridge.dim Δ.support ≤ 2) := by
  refine ⟨FourExamples.b_of_a P, fun h => ?_, fun h => ?_⟩
  · exact (Submodule.finrank_mono (Width.diffSpace_le_span P)).trans h
  · exact (Inclusion.dim_of_equations hs A den num eq red h0 (by rw [unit]; exact one_ne_zero)
      (fun M hM => (lcm M).mp hM) P nz rat).trans h

include eq red h0 unit lcm in
/-- **Remark 8.7, last sentence.** (d) holds exactly when (c) holds for some system of equations satisfied by
the list, with admissible right-hand sides. Uses: none. -/
theorem d_iff_equations :
    BetaI.Bridge.dim Δ.support ≤ 2 ↔
      ∃ P : I → MvPolynomial S K, (∀ i, P i ≠ 0) ∧
        (∀ i, AllowedRHS (applyOp S (P i) (action hs (A i)))) ∧
        Module.finrank ℚ (Width.diffSpace P) ≤ 2 := by
  constructor
  · intro h
    obtain ⟨nz, -, rhs, le⟩ := Forms.equations_of_clearing hs A Δ unit fun i j =>
      BetaI.Symbols.clear_of_dvd (eq i j) ((lcm Δ).mpr dvd_rfl i j)
    exact ⟨fun _ => Δ, fun _ => nz, rhs, le.trans h⟩
  · rintro ⟨P, nz, rhs, le⟩
    exact (chain hs A den num eq red h0 unit lcm P nz
      fun i => TwoForms.rational_of_allowed (rhs i)).2.2 le

end List

/-- The vectors whose products with `C` are polynomial, as a subspace of `⨁ (𝓡 / A)`. -/
def cleared (L : Labels) (C : MvPolynomial S K) : Submodule K (L → RowRing S ⧸ polynomialRows S) :=
  let m : RowRing S →ₗ[K] RowRing S := LinearMap.mulLeft K (C : RowRing S)
  ⨅ j, LinearMap.ker (((polynomialRows S).mapQ (polynomialRows S) m (by
    rintro _ ⟨P, rfl⟩
    exact ⟨C * P, coe_mul C P⟩)) ∘ₗ LinearMap.proj j)

theorem mem_cleared (L : Labels) (C : MvPolynomial S K) (B : L → RowRing S) :
    symbolClass B ∈ cleared L C ↔ ∀ j, ∃ N : MvPolynomial S K, (C : RowRing S) * B j = N := by
  rw [cleared, Submodule.mem_iInf]
  refine forall_congr' fun j => ?_
  rw [LinearMap.mem_ker]
  refine (Submodule.Quotient.mk_eq_zero (polynomialRows S)).trans ?_
  rw [mem_polynomialRows]
  exact exists_congr fun N => eq_comm

/-- **Remark 8.7, closing sentences on (d).** Two lists whose classes span the same space have the same `Δ`;
hence the same answer to (d). The lists may be the same with two different normal forms, and each entry may
be given by any fraction: `Δ` is determined by the classes, so common factors and cancellations have no
effect. Uses: none. -/
theorem d_of_span {I I' : Type} {L : Labels} (A : I → L → RowRing S) (A' : I' → L → RowRing S)
    (span : Submodule.span K (Set.range fun i => symbolClass (A i)) =
      Submodule.span K (Set.range fun i => symbolClass (A' i)))
    (den num : I → L → MvPolynomial S K) (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (den' num' : I' → L → MvPolynomial S K) (eq' : ∀ i j, (den' i j : RowRing S) * A' i j = num' i j)
    (red' : ∀ i j, IsRelPrime (den' i j) (num' i j))
    {Δ Δ' : MvPolynomial S K} (unit : constantCoeff Δ = 1) (unit' : constantCoeff Δ' = 1)
    (lcm : ∀ C : MvPolynomial S K, (∀ i j, den i j ∣ C) ↔ Δ ∣ C)
    (lcm' : ∀ C : MvPolynomial S K, (∀ i j, den' i j ∣ C) ↔ Δ' ∣ C) : Δ = Δ' := by
  have clears {J : Type} (B : J → L → RowRing S) (d n : J → L → MvPolynomial S K)
      (e : ∀ i j, (d i j : RowRing S) * B i j = n i j) (r : ∀ i j, IsRelPrime (d i j) (n i j))
      {D : MvPolynomial S K} (l : ∀ C : MvPolynomial S K, (∀ i j, d i j ∣ C) ↔ D ∣ C)
      (C : MvPolynomial S K) :
      D ∣ C ↔ Submodule.span K (Set.range fun i => symbolClass (B i)) ≤ cleared L C := by
    rw [← l, Submodule.span_le, Set.range_subset_iff]
    refine forall_congr' fun i => ?_
    rw [SetLike.mem_coe, mem_cleared]
    exact forall_congr' fun j => (BetaI.Symbols.clears_iff (e i j) (r i j)).symm
  have same (C : MvPolynomial S K) : Δ ∣ C ↔ Δ' ∣ C := by
    rw [clears A den num eq red lcm C, clears A' den' num' eq' red' lcm' C, span]
  obtain ⟨u, hu⟩ := (same Δ').mpr dvd_rfl
  obtain ⟨v, hv⟩ := (same Δ).mp dvd_rfl
  have nz : Δ ≠ 0 := by
    rintro rfl
    rw [map_zero] at unit
    exact zero_ne_one unit
  have one : u * v = 1 := by
    refine mul_left_cancel₀ nz ?_
    rw [← mul_assoc, ← hu, ← hv, mul_one]
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (IsUnit.of_mul_eq_one v one)
  have h1 : c = 1 := by
    have h := congrArg constantCoeff hu
    rw [map_mul, unit, unit', one_mul, hc, constantCoeff_C] at h
    exact h.symm
  rw [hu, hc, h1, C_1, mul_one]

/-- **Remark 8.7, first example.** The equation `(1 - X_p - X_q X_r)(V) F = Θ` has a solution `F` with symbol
`1/(1 - X_p - X_q X_r)`; it satisfies (b) but not (a). In the paper `(p, q, r) = (2, 3, 5)` and
`Θ = Θ_{0,1}`. Uses: none. -/
theorem first_example (hS : PrimeSet S) (Θ : Option Label) {p q r : S} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    (∃ B : RowRing S, ((1 - X p - X q * X r : MvPolynomial S K) : RowRing S) * B = 1 ∧
      applyOp S (1 - X p - X q * X r) (oneEntry hS Θ B) = basisSeed Θ) ∧
    Module.finrank ℚ
      (FourExamples.spanSupp fun _ : Unit => (1 - X p - X q * X r : MvPolynomial S K)) ≤ 2 ∧
    ¬ FourExamples.AtMostTwo fun _ : Unit => (1 - X p - X q * X r : MvPolynomial S K) := by
  have isUnit : IsUnit ((1 - X p - X q * X r : MvPolynomial S K) : RowRing S) := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.mpr ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]
    change IsUnit (constantCoeff (1 - X p - X q * X r : MvPolynomial S K))
    simp
  have inverse := isUnit.mul_val_inv
  refine ⟨⟨_, inverse, ?_⟩, FourExamples.ex1_b p q r, FourExamples.ex1_not_a p q r hpq hpr hqr⟩
  rw [equation hS Θ (R := 1) (inverse.trans (coe_one (σ := S) (R := K)).symm), ← C_1, C_apply,
    TwoForms.applyOp_monomial, one_smul]
  simp [index, Vone]

end CandidateI.Printed.FourConditions
