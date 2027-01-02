import CandidateI.Places
import CandidateI.Thin.Invariance
import ArticleOne.I4BaseMainPlace
import Mathlib.NumberTheory.Height.NumberField

/-!
# Theorem `thin` (finite trace) of Article I: the statement

Article I, Theorem 9.2 (`papers/I/thin.tex`, label `thin`). This file contains the definitions that
occur in the statement and the statement itself, `Theorem92`, in the setting of the formal
Theorem 2.1 (`I4Base.Operators`) and of the formal Theorem A(1) (`CandidateI.Places`):

* a list `B_1, …, B_t` is `A : I → L → RowRing S`, with regular entries (`RegularOperator S`);
  `F_{B_i}` is `action hs (A i)`;
* a place `v` of a number field and an embedding of `K` in the completed algebraic closure is a
  `v : I4Descenso.Place E` with `φ : K →+* evaluationField v`; the statement is for every `y` with
  `Absolute φ (φ α) (F_{B_i}) (y i)`, that is, `y_i` is the sum of the series at `φ α`, and
  `values_exist` proves that such `y` exists (`values51 φ α f`);
* `Λ` is `Λ(U)` of `CandidateI.Thin.Fam.Lam`, for the span `U` of the symbols of the list, and
  the trace at `p` is `{x ∈ Λ : x_p = 0}`, with `x_p = 0` read as true when `p ∉ S`;
* `h_aff(R)` is Mathlib's logarithmic height of the coefficient vector augmented by the
  coordinate `1`, divided by the degree of the field (absolute height).

Nothing is proved about the theorem here. The lemmas identify the definitions with the ones used
in the proofs: `limitingSupport_eq` (limit points along the support of the list),
`idealForms_eq` (the affine forms of Theorem 2.1 are the `generators` of Theorem A).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators MvPolynomial Finset
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

variable {S : Alphabet} {L : Labels} {I : Type}

/-! ### Limiting support and traces -/

/-- A symbol of a list, as a vector with finitely many nonzero entries. -/
def vec (B : L → RowRing S) : L →₀ MvPowerSeries S K := Finsupp.equivFunOnFinite.symm B

/-- The span `U` of the symbols of the list; its image in `𝒬_S` is the span `W` of the
classes. -/
def symbolSpan (A : I → L → RowRing S) : Submodule K (L →₀ MvPowerSeries S K) :=
  Submodule.span K (Set.range fun i => vec (A i))

/-- The limiting support `Λ = Λ(W) = Λ(U)` of the list. -/
def limitingSupport (A : I → L → RowRing S) : Set (S → ℝ) := Fam.Lam S K L (symbolSpan A)

/-- The trace `Λ_p = Λ ∩ {x_p = 0}`; for `p ∉ S` the condition `x_p = 0` is empty and
`Λ_p = Λ`. -/
def trace (A : I → L → RowRing S) (p : ℕ) : Set (S → ℝ) :=
  {x | x ∈ limitingSupport A ∧ ∀ h : p ∈ S, x ⟨p, h⟩ = 0}

/-- The support of the list: the dilations `s(a)` with `[X^a]B_{i,Θ} ≠ 0`. -/
def listSupport (A : I → L → RowRing S) : Set ℕ :=
  {n | ∃ i j a, MvPowerSeries.coeff a (A i j) ≠ 0 ∧ n = index S a}

theorem dil_eq_index (a : S →₀ ℕ) : Fam.dil S a = index S a := by
  unfold Fam.dil index
  exact Finsupp.prod_fintype _ _ fun _ => pow_zero _

theorem supp_vec (B : L → RowRing S) :
    Fam.supp S K L (vec B) = {n | ∃ j a, MvPowerSeries.coeff a (B j) ≠ 0 ∧ n = index S a} := by
  ext n
  simp only [Fam.supp, Set.mem_ofPred_eq, dil_eq_index]
  rfl

/-- `𝒮(U)` is the support of the list. -/
theorem suppU_le_listSupport (A : I → L → RowRing S) :
    Fam.suppU S K L (symbolSpan A) ⊆ listSupport A := by
  intro n hn
  obtain ⟨u, hu, hn⟩ := Set.mem_iUnion₂.mp hn
  refine Submodule.span_induction (p := fun u _ => Fam.supp S K L u ⊆ listSupport A)
    ?_ ?_ ?_ ?_ hu hn
  · rintro _ ⟨i, rfl⟩ m hm
    rw [supp_vec] at hm
    obtain ⟨j, a, h, e⟩ := hm
    exact ⟨i, j, a, h, e⟩
  · rintro m ⟨j, a, h, -⟩
    simp at h
  · intro u v _ _ hu hv
    exact (Fam.supp_add u v).trans (Set.union_subset hu hv)
  · intro c u _ hu
    exact (Fam.supp_smul c u).trans hu

theorem suppU_eq_listSupport (A : I → L → RowRing S) :
    Fam.suppU S K L (symbolSpan A) = listSupport A := by
  refine le_antisymm (suppU_le_listSupport A) ?_
  rintro n ⟨i, j, a, h, e⟩
  refine Set.mem_iUnion₂.mpr ⟨vec (A i), Submodule.subset_span ⟨i, rfl⟩, ?_⟩
  rw [supp_vec]
  exact ⟨j, a, h, e⟩

/-- `Λ` is the set of limit points of `x(s)` along the support of the list. -/
theorem limitingSupport_eq (A : I → L → RowRing S) :
    limitingSupport A = Fam.limSupport S (listSupport A) := by
  unfold limitingSupport Fam.Lam
  rw [suppU_eq_listSupport]

/-! ### Values, relations and heights -/

variable [Fintype I]

/-- The affine forms (ideal) of Theorem 2.1 evaluated at `α`: `Σ c_i Z_i − F_C(α)` for
`c_i ∈ K` such that `C = Σ c_i B_i` is a polynomial vector; `F_C = expression S L C` is a
rational function and `F_C(α) = k`. -/
def idealForms (A : I → L → RowRing S) (α : K) : Set (MvPolynomial I K) :=
  {P | ∃ (c : I → K) (C : L → MvPolynomial S K),
    (∀ j, (C j : RowRing S) = ∑ i, c i • A i j) ∧
    ∃ k, RegularValue (expression S L C) α k ∧ P = affine c k}

/-- The affine forms of Theorem 2.1 are the generators used in Theorem A. -/
theorem idealForms_eq (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (α : K) :
    idealForms A α = generators (fun i => action hs (A i)) α := by
  ext P
  constructor
  · rintro ⟨c, C, hC, k, hk, rfl⟩
    refine ⟨c, k, ?_, rfl⟩
    rw [← actionCombination, ← funext hC, polynomialAction]
    exact hk
  · rintro ⟨c, k, hk, rfl⟩
    have rat : (∑ i, c i • action hs (A i)) ∈ rational := by
      obtain ⟨N, D, h, -, -⟩ := hk
      exact ⟨N, D, h⟩
    obtain ⟨C, hC, eq⟩ := (polynomialRealization hs A c).mp ((actionCriterion hs A reg c).mp rat)
    exact ⟨c, C, hC, k, eq ▸ hk, rfl⟩

/-- The vector of the coefficients of `R`, augmented by the coordinate `1`. -/
def coeffVector {E₀ : Type} [Field E₀] (R : MvPolynomial I E₀) : Option R.support → E₀ :=
  fun o => o.elim 1 fun m => R.coeff m

/-- `h_aff(R)`: the absolute logarithmic height of the coefficient vector augmented by `1`. -/
def haff {E₀ : Type} [Field E₀] [NumberField E₀] (R : MvPolynomial I E₀) : ℝ :=
  Height.logHeight (coeffVector R) / Module.finrank ℚ E₀

variable {F : Type} [NormedField F]

/-- `R(y)` for `R` with coefficients in a subfield `E₀` of `K`, at the realization `φ`. -/
def evalAt (φ : K →+* F) {E₀ : IntermediateField ℚ K} (y : I → F) (R : MvPolynomial I E₀) : F :=
  eval₂Hom (φ.comp (algebraMap E₀ K)) y R

/-- `R` lies outside the ideal generated by the affine forms evaluated at `α`. -/
def Outside (A : I → L → RowRing S) (α : K) {E₀ : IntermediateField ℚ K}
    (R : MvPolynomial I E₀) : Prop :=
  MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms A α)

/-! ### The three assertions -/

/-- **(a)** The transcendence degree of `K(y)` over `K` is the class rank of the list, and the
ideal of relations over `K` among the `y_i` is generated by the affine forms evaluated at `α`. -/
def PartA (φ : K →+* F) (A : I → L → RowRing S) (α : K) (y : I → F) : Prop :=
  let _ := φ.toAlgebra
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank A : Cardinal) ∧
    RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] F).toRingHom = Ideal.span (idealForms A α)

/-- **(b)** For `u ≥ 1` and a number field `E₀` there is `C` such that every `R ∈ E₀[Y]` of
degree at most `u` outside the ideal satisfies `log⁺ |R(y)|_v⁻¹ ≤ C (1 + h_aff(R))`. Since `0⁻¹`
is `0` here, `R(y) ≠ 0` (which the printed inequality contains) is stated. -/
def PartB (φ : K →+* F) (A : I → L → RowRing S) (α : K) (y : I → F) : Prop :=
  ∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀], ∃ C : ℝ,
    ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u → Outside A α R →
      evalAt φ y R ≠ 0 ∧ Real.posLog ‖evalAt φ y R‖⁻¹ ≤ C * (1 + haff R)

/-- **(c)** For every `ε > 0` there is `C_ε` such that the same polynomials satisfy
`log⁺ |R(y)|_v⁻¹ ≤ C_ε (1 + h_aff(R))^{1+ε}`. -/
def PartC (φ : K →+* F) (A : I → L → RowRing S) (α : K) (y : I → F) : Prop :=
  ∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀], ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u → Outside A α R →
      evalAt φ y R ≠ 0 ∧ Real.posLog ‖evalAt φ y R‖⁻¹ ≤ C * (1 + haff R) ^ (1 + ε)

/-- The hypotheses of Theorem `thin` on the list, the prime, the point and the place, followed
by a conclusion `P φ A α y`. -/
def ForFiniteTrace
    (P : ∀ {S : Alphabet} {L : Labels} {I : Type} [Fintype I] {F : Type} [NormedField F]
      (_ : K →+* F) (_ : I → L → RowRing S) (_ : K) (_ : I → F), Prop) : Prop :=
  ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
    (A : I → L → RowRing S), (∀ i j, RegularOperator S (A i j)) →
  ∀ p : ℕ, p.Prime → (trace A p).Finite →
  ∀ (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
  ∀ y : I → I4Descenso.evaluationField v,
    (∀ i, Absolute φ (φ α) (action hs (A i)) (y i)) → P φ A α y

/-- **Theorem `thin` (finite trace)**, the statement. The numbers `y_i` are the sums of the
absolutely convergent series `F_{B_i}(α)` at the place (their existence is `values_exist`). -/
def Theorem92 : Prop :=
  ForFiniteTrace fun φ A α y => PartA φ A α y ∧ PartB φ A α y ∧ PartC φ A α y

/-- Assertions (a) and (c), which the paper proves without Lemma `ev`. -/
def Theorem92AC : Prop := ForFiniteTrace fun φ A α y => PartA φ A α y ∧ PartC φ A α y

/-- The values exist: the series converge absolutely at every contracting place. -/
theorem values_exist {F : Type} [NormedField F] [CompleteSpace F] (hs : PrimeSet S)
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j)) (φ : K →+* F) {α : K}
    (lt : ‖φ α‖ < 1) (i : I) : Absolute φ (φ α) (action hs (A i))
      (values51 φ α (fun i => action hs (A i)) i) :=
  Places.absolute hs (solutions hs A reg) φ lt i

end
end CandidateI.Thin.Final
