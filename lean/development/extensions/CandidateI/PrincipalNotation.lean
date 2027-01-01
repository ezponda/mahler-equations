import CandidateI.PascalAbstract
import CandidateI.PascalTriple
import CandidateI.ShiftsPrinted
import CandidateI.Thin.FinalMain
import CandidateI.SparsePlaceCorollary
import ArticleOne.I4BaseMain

/-!
# Changes of notation for `CandidateI.Principal`

The lemmas used in the proofs of `CandidateI.Principal`. They pass from the notation of the
development to the one of the printed statements. None of them is a statement of the paper, except
`functionForms`, which is Theorem 2.1 (a) and is quoted there as `theorem_2_1_a`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField
open I4Base.Operators (action)
open CandidateI.Thin.Final (listSupport limitingSupport trace haff idealForms)
open scoped Classical IntermediateField ComplexConjugate

noncomputable section
namespace CandidateI.PrincipalNotation

variable {I : Type} [Fintype I] {S : Alphabet} {L : Labels}

theorem absoluteOf {f : Series} {α : K} {y : ℂ} (conv : Converges f)
    (lt : ‖embed α‖ < 1) (h : HasSum (term f (embed α)) y) : Absolute embed (embed α) f y :=
  ⟨h, conv _ lt⟩

theorem symbolForm {F : Type} [NormedField F] (hS : PrimeSet S) (φ : K →+* F)
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j)) {α : K} {y : I → F}
    (h : Specialization.RankAndIdeal φ (fun i => action hS (B i)) α y) :
    let _ := φ.toAlgebra
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] F).toRingHom = Ideal.span (idealForms B α) :=
  ⟨h.1.trans (congrArg Nat.cast (Operators.actionRank hS B reg)),
    h.2.trans (congrArg Ideal.span (Thin.Final.idealForms_eq hS B reg α).symm)⟩

theorem constants {E : Type} [Field E] [Algebra K E] (x : K) :
    Functional.formalMap (L := E) (PowerSeries.C x) =
      CoeffExtension.rationalLaurent (Functional.constMap x) := by
  simp [Functional.formalMap, CoeffExtension.rationalLaurent, CoeffExtension.polynomialLaurent,
    CoeffExtension.extend]

theorem complexForm (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) {α : K} (lt : ‖embed α‖ < 1)
    (h : Specializes (fun i => action hS (B i)) α) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) := by
  obtain ⟨conv, y, vals, rank, ideal⟩ := h
  exact ⟨y, fun i => absoluteOf (conv i) lt (vals i),
    rank.trans (congrArg Nat.cast (Operators.actionRank hS B reg)),
    ideal.trans (congrArg Ideal.span (Thin.Final.idealForms_eq hS B reg α).symm)⟩

omit [Fintype I] in
theorem support_mem (B : I → L → RowRing S) (s : ℕ) :
    FacePrinted.PrintedSupport B s ↔ s ∈ listSupport B :=
  ⟨fun ⟨i, j, a, e, h⟩ => ⟨i, j, a, h, e⟩, fun ⟨i, j, a, h, e⟩ => ⟨i, j, a, e, h⟩⟩

omit [Fintype I] in
theorem support_set (B : I → L → RowRing S) :
    FacePrinted.PrintedSupport B = fun s => s ∈ listSupport B :=
  funext fun s => propext (support_mem B s)

omit [Fintype I] in
theorem limit_mem (B : I → L → RowRing S) (x : S → ℝ) :
    PairconesPrinted.PrintedLimit (FacePrinted.PrintedSupport B) x ↔ x ∈ limitingSupport B := by
  rw [Thin.Final.limitingSupport_eq, support_set]
  rfl

omit [Fintype I] in
/-- The set `𝓝` for `J` is contained in the one for the integer `⌈J⌉`. -/
theorem larger (B : I → L → RowRing S) (M : ℕ) (J : ℝ) :
    {n : ℕ | 0 < n ∧ (n : ℝ) ≤ J * Real.exp M ∧ ∃ s : ℕ, s ∈ listSupport B ∧
      Real.exp M / (M : ℝ) ^ (Fintype.card S + 2) ≤ s ∧ s ∣ n} ⊆
      ShiftsPrinted.printedN S (fun s => s ∈ listSupport B) (Real.exp M) M ⌈J⌉₊ := by
  rintro n ⟨pos, le, s⟩
  exact ⟨pos, le.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil J) (Real.exp_pos _).le), s⟩

/-- Independent symbols give independent classes of functions. -/
theorem classes_independent (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => Operators.symbolClass (B i)) :
    LinearIndependent K (cl ∘ fun i => action hS (B i)) := by
  rw [Fintype.linearIndependent_iff] at independent ⊢
  refine fun c h => independent c ?_
  have zero : cl (∑ i, c i • action hS (B i)) = 0 := by
    simpa only [map_sum, map_smul, Function.comp_apply] using h
  have rat : (∑ i, c i • action hS (B i)) ∈ rational :=
    (Submodule.Quotient.mk_eq_zero rational).mp zero
  funext j
  have h := (Submodule.Quotient.mk_eq_zero _).mpr
    ((Operators.actionCriterion hS B reg c).mp rat j)
  rw [← Submodule.mkQ_apply] at h
  simpa only [Operators.symbolClass, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    map_sum, map_smul] using h

/-- Theorem 2.1 (a). -/
theorem functionForms (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (E : Type) [Field E] [Algebra K E] :
    letI : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
      CoeffExtension.rationalLaurent.toAlgebra
    let F : I → LaurentSeries E := fun i => Functional.formalMap (action hS (B i))
    Algebra.trdeg (FractionRing (Polynomial E))
        (IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range F)) =
      (Operators.classRank B : Cardinal) ∧
    RingHom.ker (aeval F : MvPolynomial I (FractionRing (Polynomial E)) →ₐ[_] _).toRingHom =
      Ideal.span {P | ∃ (c : I → K) (A : L → MvPolynomial S K) (r : FractionRing (Polynomial E)),
        (∀ j, (A j : RowRing S) = ∑ i, c i • B i j) ∧
        CoeffExtension.rationalLaurent r = Functional.formalMap (expression S L A) ∧
        P = (∑ i, C (Functional.constMap (c i)) * X i) - C r} := by
  let _ : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
    CoeffExtension.rationalLaurent.toAlgebra
  let _ : Algebra K (FractionRing (Polynomial E)) :=
    (Functional.constMap (K := K) (L := E)).toAlgebra
  intro F
  obtain ⟨b, h⟩ := Operators.functions hS B reg
  obtain ⟨rank, ideal⟩ := h E
  let r₀ (i : I) : FractionRing (Polynomial E) := Functional.regularMap (L := E) embed (b i)
  have shape (c : I → K) : ∑ i, C (Functional.constMap (c i)) * (X i - C (r₀ i)) =
      (∑ i, C (Functional.constMap (c i)) * X i) -
        C (∑ i, Functional.constMap (c i) * r₀ i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, map_sum, map_mul]
  have const (c : I → K) (A : L → MvPolynomial S K)
      (hA : ∀ j, (A j : RowRing S) = ∑ i, c i • B i j) :
      CoeffExtension.rationalLaurent (∑ i, Functional.constMap (c i) * r₀ i) =
        Functional.formalMap (L := E) (expression S L A) := by
    have zero : aeval F (∑ i, C (Functional.constMap (c i)) * (X i - C (r₀ i))) = 0 := by
      change _ ∈ RingHom.ker (aeval F).toRingHom
      exact ideal ▸ Ideal.subset_span ⟨c, fun j => ⟨A j, hA j⟩, rfl⟩
    rw [shape, map_sub, sub_eq_zero, aeval_C] at zero
    refine zero.symm.trans ?_
    rw [← Operators.polynomialAction hS A, funext hA, Operators.actionCombination, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_X, PowerSeries.smul_eq_C_mul, map_mul, constants]
    rfl
  refine ⟨rank, ideal.trans (congrArg Ideal.span (Set.ext fun P => ⟨?_, ?_⟩))⟩
  · rintro ⟨c, hc, rfl⟩
    choose A hA using hc
    exact ⟨c, A, _, hA, const c A hA, shape c⟩
  · rintro ⟨c, A, r, hA, hr, rfl⟩
    have e : r = ∑ i, Functional.constMap (c i) * r₀ i :=
      CoeffExtension.rationalLaurent.injective (hr.trans (const c A hA).symm)
    exact ⟨c, fun j => ⟨A j, hA j⟩, by rw [e]; exact (shape c).symm⟩

theorem pascal_iff (G : Series) :
    (PowerSeries.constantCoeff G = 0 ∧ G = PowerSeries.X + V 2 G + V 3 G) ↔ Pascal G := by
  rw [Pascal, sub_sub, sub_eq_iff_eq_add, ← add_assoc]

theorem pascal_unique :
    ∃! G : Series, PowerSeries.constantCoeff G = 0 ∧ G = PowerSeries.X + V 2 G + V 3 G :=
  ⟨ArticleI.G, (pascal_iff _).mpr pascalG, fun f h => pascalUnique ((pascal_iff f).mp h)⟩

theorem pascal_converges {G : Series} (zero : PowerSeries.constantCoeff G = 0)
    (eq : G = PowerSeries.X + V 2 G + V 3 G) (w : ℂ) (lt : ‖w‖ < 1) :
    Summable fun n => ‖embed (PowerSeries.coeff n G) * w ^ n‖ := by
  have sol : SolutionOn pair G := by
    simpa [Vone] using pascalSolution ((pascal_iff G).mp ⟨zero, eq⟩) one_pos
  exact converges sol w lt

/-- The first paragraph of the abstract, for a series with the printed equation. -/
theorem pascalValues {G : Series} (zero : PowerSeries.constantCoeff G = 0)
    (eq : G = PowerSeries.X + V 2 G + V 3 G) {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let g : ℂ → ℂ := fun w => ∑' n, embed (PowerSeries.coeff n G) * w ^ n
    let y : Fin 3 → ℂ := ![g (embed α), g (embed α ^ 2), g (embed α ^ 3)]
    AlgebraicIndependent K ![y 0, y 1] ∧ AlgebraicIndependent K ![y 0, y 2] ∧
      AlgebraicIndependent K ![y 1, y 2] ∧
      RingHom.ker (aeval y : MvPolynomial (Fin 3) K →ₐ[K] ℂ).toRingHom =
        Ideal.span {X 0 - X 1 - X 2 - C α} := by
  intro g y
  obtain ⟨z, h₀, h₁, h₂, i₀₁, i₀₂, i₁₂, ideal⟩ :=
    PascalAbstract.pascal_abstract ((pascal_iff G).mp ⟨zero, eq⟩) ⟨nz, lt⟩
  have same : y = z := by
    funext i
    fin_cases i
    exacts [h₀.tsum_eq, h₁.tsum_eq, h₂.tsum_eq]
  rw [same]
  exact ⟨i₀₁, i₀₂, i₁₂, ideal⟩

end CandidateI.PrincipalNotation
end
