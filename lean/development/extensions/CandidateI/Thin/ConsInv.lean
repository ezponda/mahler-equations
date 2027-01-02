import CandidateI.Thin.ConsBase

/-!
# Lemma `thininv` (Lemma 9.1) for classes in `𝒬_S`

Article I, `papers/I/thin.tex`, Lemma `thininv`, with `W` the span of the classes of a list in
`𝒬_S = (⊕_Θ ℛ)/(⊕_Θ A)` (`papers/I/operators.tex`, Section `operatorspace`). The model of
`Thin/Invariance*.lean` works with vectors of power series and represents the image `W` of `U` by
`U ⊔ polyVec`. Here:

* `mem_polynomialRows_iff_finite`: the polynomial rows `A` (the image of `MvPolynomial`, as in the
  stable `symbolClass`) are the power series with finitely many monomials (`Fam.polyVec`).
* `classMap`, `ker_classMap`, `map_symbolSpan`: the class map on symbol vectors has kernel
  `polyVec` and maps the span `U` of the symbols onto the span `W` of the classes `symbolClass`.
* `limitingSupport_eq_of_classes`, `limitingSupport_eq_empty_iff`: (a) with classes.
* `limitingSupport_mul_sub`, `limitingSupport_monomial`: (b) for `PU`.
* The printed space: `regularRows S` (fractions of `ℛ`, expanded at the origin: `D B = N` with
  `D(0) = 1`), `PrintedQ S = ℛ/A`, the identification `toModel : ℛ/A → K[[X]]/A`, injective
  (`toModel_injective`); `limitingSupport_eq_of_printed`, `limitingSupport_eq_empty_iff_printed`:
  (a) for classes in the printed `𝒬_S`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base.Operators Finset CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {S : Alphabet} {L : Labels}

/-- The polynomial rows are the power series with finitely many monomials. -/
theorem mem_polynomialRows_iff_finite (B : RowRing S) :
    B ∈ polynomialRows S ↔ {a | MvPowerSeries.coeff a B ≠ 0}.Finite := by
  rw [mem_polynomialRows]
  constructor
  · rintro ⟨P, rfl⟩
    refine P.support.finite_toSet.subset fun a ha => ?_
    rw [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at ha
    exact MvPolynomial.mem_support_iff.mpr ha
  · intro h
    refine ⟨∑ a ∈ h.toFinset, MvPolynomial.monomial a (MvPowerSeries.coeff a B), ?_⟩
    ext b
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    by_cases hb : MvPowerSeries.coeff b B = 0 <;> simp [MvPolynomial.coeff_monomial, hb]

/-- The class map on symbol vectors. -/
def classMap : (L →₀ RowRing S) →ₗ[K] (L → RowRing S ⧸ polynomialRows S) :=
  LinearMap.pi fun j => (polynomialRows S).mkQ ∘ₗ Finsupp.lapply j

theorem classMap_vec (B : L → RowRing S) : classMap (vec B) = symbolClass B := by
  funext j
  simp [classMap, vec, symbolClass]

theorem ker_classMap : LinearMap.ker (classMap (S := S) (L := L)) = Fam.polyVec S K L := by
  ext u
  simp only [LinearMap.mem_ker, funext_iff, classMap, LinearMap.pi_apply, LinearMap.comp_apply,
    Finsupp.lapply_apply, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
    mem_polynomialRows_iff_finite]
  rfl

theorem map_symbolSpan {I : Type} (A : I → L → RowRing S) :
    (symbolSpan A).map classMap = Submodule.span K (Set.range (symbolClass ∘ A)) := by
  unfold symbolSpan
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2

/-- **Lemma `thininv`(a), with classes**: the limiting support depends only on the span `W` of
the classes in `𝒬_S`. -/
theorem limitingSupport_eq_of_classes {I I' : Type} [Fintype I] [Fintype I']
    (A : I → L → RowRing S) (A' : I' → L → RowRing S)
    (h : Submodule.span K (Set.range (symbolClass ∘ A)) =
      Submodule.span K (Set.range (symbolClass ∘ A'))) :
    limitingSupport A = limitingSupport A' := by
  have : FiniteDimensional K (symbolSpan A) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K (symbolSpan A') :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  unfold limitingSupport
  refine Fam.lam_eq_of_sup_eq (symbolSpan A) (symbolSpan A') ?_
  rw [← ker_classMap, ← Submodule.comap_map_eq, ← Submodule.comap_map_eq, map_symbolSpan,
    map_symbolSpan, h]

/-- **Lemma `thininv`(a), with classes**: the limiting support is empty iff `W = 0`. -/
theorem limitingSupport_eq_empty_iff (hs : PrimeSet S) {I : Type} [Fintype I]
    (A : I → L → RowRing S) : limitingSupport A = ∅ ↔ ∀ i, symbolClass (A i) = 0 := by
  have : FiniteDimensional K (symbolSpan A) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  unfold limitingSupport
  rw [Fam.lam_empty_iff hs (symbolSpan A), ← ker_classMap]
  unfold symbolSpan
  rw [Submodule.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, classMap_vec]

theorem symbolSpan_mul {I : Type} (P : RowRing S) (A : I → L → RowRing S) :
    symbolSpan (fun i j => P * A i j) = (symbolSpan A).map (Fam.mulVec S P) := by
  unfold symbolSpan
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  ext j
  simp [vec, Fam.mulVec_apply]

/-- **Lemma `thininv`(b)**, `Λ(PU) ⊂ Λ(U)` for a polynomial `P`. -/
theorem limitingSupport_mul_sub (hs : PrimeSet S) {I : Type} (P : MvPolynomial S K)
    (A : I → L → RowRing S) :
    limitingSupport (fun i j => (P : RowRing S) * A i j) ⊆ limitingSupport A := by
  unfold limitingSupport
  rw [symbolSpan_mul]
  exact Fam.lam_mul_sub S hs _ ((mem_polynomialRows_iff_finite _).mp ⟨P, rfl⟩) _

/-- **Lemma `thininv`(b)**, equality for a monomial. -/
theorem limitingSupport_monomial (hs : PrimeSet S) {I : Type} (e : S →₀ ℕ)
    (A : I → L → RowRing S) :
    limitingSupport (fun i j => MvPowerSeries.monomial e (1 : K) * A i j) = limitingSupport A := by
  unfold limitingSupport
  rw [symbolSpan_mul]
  exact Fam.lam_monomial S hs e _

/-! ### The printed space `𝒬_S` -/

/-- The fractions of `ℛ`, expanded at the origin: `D B = N` with polynomials, `D(0) = 1`. -/
def regularRows (S : Alphabet) : Submodule K (RowRing S) where
  carrier := {B | RegularOperator S B}
  add_mem' := by
    rintro B B' ⟨N, D, hD, h⟩ ⟨N', D', hD', h'⟩
    refine ⟨D' * N + D * N', D * D', by rw [map_mul, hD, hD', one_mul], ?_⟩
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_add]
    rw [← h, ← h']
    ring
  zero_mem' := ⟨0, 1, map_one _, by simp⟩
  smul_mem' := by
    rintro c B ⟨N, D, hD, h⟩
    refine ⟨MvPolynomial.C c * N, D, hD, ?_⟩
    rw [MvPowerSeries.smul_eq_C_mul]
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_C]
    rw [← h]
    ring

theorem polynomialRows_le_regularRows : polynomialRows S ≤ regularRows S := by
  intro B hB
  obtain ⟨P, rfl⟩ := mem_polynomialRows.mp hB
  exact ⟨P, 1, map_one _, by rw [MvPolynomial.coe_one, one_mul]⟩

/-- One component `ℛ/A` of the printed `𝒬_S`. -/
abbrev PrintedQ (S : Alphabet) :=
  regularRows S ⧸ (polynomialRows S).comap (regularRows S).subtype

/-- The identification of `ℛ/A` with its image in `K[[X]]/A`. -/
def toModel : PrintedQ S →ₗ[K] RowRing S ⧸ polynomialRows S :=
  Submodule.mapQ _ _ (regularRows S).subtype le_rfl

theorem toModel_injective : Function.Injective (toModel (S := S)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, toModel, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact hx

/-- The classes in the printed `𝒬_S` of a list with entries in `ℛ`. -/
def printedClass {I : Type} (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    (i : I) : L → PrintedQ S :=
  fun j => Submodule.Quotient.mk ⟨A i j, reg i j⟩

/-- The identification, applied to each entry. -/
def toModelPi : (L → PrintedQ S) →ₗ[K] (L → RowRing S ⧸ polynomialRows S) :=
  LinearMap.pi fun j => toModel ∘ₗ LinearMap.proj j

theorem toModelPi_printedClass {I : Type} (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (i : I) :
    toModelPi (printedClass A reg i) = symbolClass (A i) := by
  funext j
  simp only [toModelPi, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    printedClass, toModel, Submodule.mapQ_apply]
  rfl

/-- **Lemma `thininv`(a) for classes in the printed `𝒬_S`**: the limiting support depends only on
the span of the classes. -/
theorem limitingSupport_eq_of_printed {I I' : Type} [Fintype I] [Fintype I']
    (A : I → L → RowRing S) (A' : I' → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (reg' : ∀ i j, RegularOperator S (A' i j))
    (h : Submodule.span K (Set.range (printedClass A reg)) =
      Submodule.span K (Set.range (printedClass A' reg'))) :
    limitingSupport A = limitingSupport A' := by
  refine limitingSupport_eq_of_classes A A' ?_
  have e : ∀ {J : Type} (B : J → L → RowRing S) (rb : ∀ i j, RegularOperator S (B i j)),
      Set.range (symbolClass ∘ B) = toModelPi '' Set.range (printedClass B rb) := by
    intro J B rb
    rw [← Set.range_comp]
    congr 1
  rw [e A reg, e A' reg', ← Submodule.map_span, ← Submodule.map_span, h]

/-- **Lemma `thininv`(a) for classes in the printed `𝒬_S`**: empty iff `W = 0`. -/
theorem limitingSupport_eq_empty_iff_printed (hs : PrimeSet S) {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j)) :
    limitingSupport A = ∅ ↔ ∀ i, printedClass A reg i = 0 := by
  rw [limitingSupport_eq_empty_iff hs]
  refine forall_congr' fun i => ?_
  rw [← toModelPi_printedClass A reg i]
  constructor
  · intro h
    funext j
    apply toModel_injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun h j
  · intro h
    rw [h, map_zero]

end
end CandidateI.Thin.Cons
