import ArticleOne.I4DescensoRationalGrowth
import CandidateI.Sections.ExtendedBasis

/-!
# Article I, Section 13: "Return to the original coordinates"

The auxiliary list consists of series with rational coefficients: to each index `j` belong a type and a fraction. The type is the seed `ι` or a triple `(g, i, k)`, that is,
the `i`-th element of the integral seed basis of Section 3 for the modulus `g` and the weight `k`; its seed is `seedSeries`. The fraction is a power series over `ℚ` in the variables
`X_p`, rational and regular at the origin (`RationalBands.representedWeights`); over `K` it is `fraction`.

* `types_separate`: "Distinct types are separate summands of the class space."
* `auxiliary_classes_independent`: the auxiliary classes are linearly independent over `K` in `K((z))/K(z)`.
* `original_coordinates`: "In this basis the original functions have a coefficient matrix of rank `r`, up to rational functions regular in the disc."

No external input is used.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Descenso
open scoped Classical

namespace CandidateI.Text.AuxiliaryList
noncomputable section

variable {S : Alphabet} {J : Type}

/-! ### The seeds of the integral bases -/

/-- The modulus and the weight of a type; `none` for the seed `ι`. -/
def levelWeight (τ : Option BasisSeed) : Option (ℕ × ℕ) := τ.map fun b => (b.g, b.k)

/-- The conductor and the weight of a seed `n^k χ(n)` with `χ` primitive; `none` for the seed `ι`. -/
def labelLevelWeight (h : Option Label) : Option (ℕ × ℕ) := h.map fun l => (l.level, l.weight)

/-- Each seed of an integral basis is a combination over `K` of the seeds of primitive characters with its modulus and its weight. -/
theorem exists_coordinates (τ : Option BasisSeed) : ∃ a : Option Label →₀ K,
    Finsupp.linearCombination K basisSeed a = seedSeries τ ∧ ∀ h ∈ a.support, labelLevelWeight h = levelWeight τ := by
  suffices mem : seedSeries τ ∈ Submodule.span K (basisSeed '' {h | labelLevelWeight h = levelWeight τ}) by
    obtain ⟨a, ha, e⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp mem
    exact ⟨a, e, fun h hh => (Finsupp.mem_supported K a).mp ha hh⟩
  cases τ with
  | none => exact Submodule.subset_span ⟨none, rfl, rfl⟩
  | some b =>
    have mem : seedSeries (some b) ∈
        Submodule.span K (Set.range (periodicSeed b.g b.k ∘ (chosenSeeds b.g).v)) := Submodule.subset_span ⟨b.i, rfl⟩
    rw [((chosenSeeds b.g).good b.k).2.2] at mem
    refine Submodule.span_mono ?_ mem
    rintro _ ⟨χ, hχ, rfl⟩
    refine ⟨some ⟨b.g, NeZero.pos b.g, χ, hχ, b.k⟩, rfl, ?_⟩
    ext n
    simp [ArticleI.weighted, basisSeed, seed, seedSequence, labelValue]

theorem exists_dual {V ι : Type*} [AddCommGroup V] [Module K V] {v : ι → V} (li : LinearIndependent K v) (i₀ : ι) :
    ∃ ψ : V →ₗ[K] K, ∀ i, ψ (v i) = if i = i₀ then 1 else 0 := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ((Finsupp.lapply i₀ : (ι →₀ K) →ₗ[K] K) ∘ₗ li.repr)
  refine ⟨ψ, fun i => ?_⟩
  have h := LinearMap.congr_fun hψ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, li.repr_eq_single i _ rfl, Finsupp.lapply_apply, Finsupp.single_apply] at h
  exact h

/-- A linear functional separates the type `τ₀` from all the other types of its modulus and weight. -/
theorem exists_dual_seed (τ₀ : Option BasisSeed) :
    ∃ ψ : Series →ₗ[K] K, ∀ τ, levelWeight τ = levelWeight τ₀ → ψ (seedSeries τ) = if τ = τ₀ then 1 else 0 := by
  cases τ₀ with
  | none =>
    refine ⟨PowerSeries.coeff 1, fun τ h => ?_⟩
    obtain rfl : τ = none := Option.map_eq_none_iff.mp h
    rw [ite_eq_left rfl]
    simp [seedSeries, basisSeed, seed, seedSequence, impulse]
  | some b =>
    obtain ⟨ψ, hψ⟩ := exists_dual ((chosenSeeds b.g).good b.k).1 b.i
    refine ⟨ψ, fun τ h => ?_⟩
    cases τ with
    | none => exact absurd h (by simp [levelWeight])
    | some c =>
      obtain ⟨g, i, k⟩ := b
      obtain ⟨g', i', k'⟩ := c
      obtain ⟨rfl, rfl⟩ : g' = g ∧ k' = k := by simpa [levelWeight] using h
      refine (hψ i').trans ?_
      simp only [Option.some.injEq, BasisSeed.mk.injEq, heq_eq_eq, true_and, and_true]

/-- Coordinates of the seeds in the seeds of primitive characters, and a functional that separates one type from all the others. -/
theorem exists_separating (a : Option BasisSeed → Option Label →₀ K)
    (ha : ∀ τ, Finsupp.linearCombination K basisSeed (a τ) = seedSeries τ ∧ ∀ h ∈ (a τ).support, labelLevelWeight h = levelWeight τ)
    (τ₀ : Option BasisSeed) : ∃ ℓ : (Option Label →₀ K) →ₗ[K] K, ∀ τ, ℓ (a τ) = if τ = τ₀ then 1 else 0 := by
  obtain ⟨ψ, hψ⟩ := exists_dual_seed τ₀
  let T : Set (Option Label) := {h | labelLevelWeight h = levelWeight τ₀}
  refine ⟨ψ ∘ₗ Finsupp.linearCombination K basisSeed ∘ₗ (Finsupp.supported K K T).subtype ∘ₗ Finsupp.restrictDom K K T, fun τ => ?_⟩
  change ψ (Finsupp.linearCombination K basisSeed (Finsupp.filter (· ∈ T) (a τ))) = _
  by_cases same : levelWeight τ = levelWeight τ₀
  · have all : Finsupp.filter (· ∈ T) (a τ) = a τ :=
      (Finsupp.filter_eq_self_iff _ _).mpr fun h hh => ((ha τ).2 h (Finsupp.mem_support_iff.mpr hh)).trans same
    rw [all, (ha τ).1]
    exact hψ τ same
  · have zero : Finsupp.filter (· ∈ T) (a τ) = 0 := by
      refine (Finsupp.filter_eq_zero_iff _ _).mpr fun h hT => ?_
      by_contra hh
      exact same (((ha τ).2 h (Finsupp.mem_support_iff.mpr hh)).symm.trans hT)
    rw [zero, map_zero, map_zero, ite_eq_right fun e => same (congrArg levelWeight e)]

/-! ### Distinct types are separate summands -/

/-- The fraction of the index `j`, as an operator series over `K`. -/
def fraction (A : Data S J) (j : J) : RowRing S := weightArray S fun s => algebraMap ℚ K (A.c j s)

/-- The action of an operator series is linear in the series on which it acts. -/
def onSeries (hS : PrimeSet S) (B : RowRing S) : Series →ₗ[K] Series where
  toFun f := operateRow hS B f
  map_add' f g := by
    refine profileExt hS ?_ fun y hy => ?_
    · simp only [map_add, operateRow_zeroCoeff, add_zero]
    · simp only [map_add, operateRow_profile hS _ _ hy, mul_add]
  map_smul' c f := by
    refine profileExt hS ?_ fun y hy => ?_
    · rw [RingHom.id_apply, operateRow_zeroCoeff, PowerSeries.smul_eq_C_mul, map_mul, operateRow_zeroCoeff, mul_zero]
    · simp only [map_smul, RingHom.id_apply, operateRow_profile hS _ _ hy, mul_smul_comm]

/-- An auxiliary series is its fraction applied to the seed of its type. -/
theorem auxiliary_eq (hS : PrimeSet S) (A : Data S J) (j : J) :
    embeddedInput A j = operateRow hS (fraction A j) (seedSeries (A.kind j)) := by
  rw [embeddedInput_weighted]
  refine profileExt hS ?_ fun y hy => ?_
  · rw [weightedZero, operateRow_zeroCoeff]
  · rw [weightedRow hS hy, operateRow_profile hS _ _ hy]
    rfl

theorem fraction_regular (hS : PrimeSet S) [Fintype J] (A : Data S J)
    (represented : RationalBands.representedWeights S hS A.kind A.c) (j : J) : RegularOperator S (fraction A j) := by
  obtain ⟨d, n, unit, eq⟩ := (represented j).2 ⟨j, rfl⟩
  obtain ⟨D, N, one, eq⟩ := RationalBands.normalizeDenominator unit eq
  have coe (P : MvPolynomial S ℚ) : MvPowerSeries.map (algebraMap ℚ K) (P : MvPowerSeries S ℚ) =
      (MvPolynomial.map (algebraMap ℚ K) P : RowRing S) := by
    ext a
    rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  refine ⟨MvPolynomial.map (algebraMap ℚ K) N, MvPolynomial.map (algebraMap ℚ K) D, ?_, ?_⟩
  · rw [MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_eq, one, map_one]
  · rw [← coe, ← coe, ← eq, map_mul]
    rfl

/-- A combination of auxiliary series is a rational function exactly when, for each type, the combination of the fractions of that type is a polynomial. -/
theorem combination_rational_iff (hS : PrimeSet S) [Fintype J] (A : Data S J)
    (represented : RationalBands.representedWeights S hS A.kind A.c) (c : J → K) :
    (∑ j, c j • embeddedInput A j) ∈ rational ↔
      ∀ τ, (∑ j with A.kind j = τ, c j • fraction A j) ∈ Operators.polynomialRows S := by
  constructor
  · intro rat τ₀
    choose a ha using exists_coordinates
    obtain ⟨ℓ, hℓ⟩ := exists_separating a ha τ₀
    let L : Labels := Finset.univ.biUnion fun j => (a (A.kind j)).support
    let B (j : J) (h : L) : RowRing S := a (A.kind j) h.val • fraction A j
    have read (j : J) (x : Option Label → Series) : ∑ h : L, a (A.kind j) h.val • x h.val = (a (A.kind j)).sum fun h u => u • x h := by
      rw [Finset.sum_coe_sort L fun h => a (A.kind j) h • x h]
      refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun j => (a (A.kind j)).support) (Finset.mem_univ j)) ?_).symm
      intro h _ out
      rw [Finsupp.notMem_support_iff.mp out, zero_smul]
    have act (j : J) : Operators.action hS (B j) = embeddedInput A j := by
      have e : seedSeries (A.kind j) = ∑ h : L, a (A.kind j) h.val • basisSeed h.val := by
        rw [read j basisSeed, ← (ha (A.kind j)).1, Finsupp.linearCombination_apply]
      rw [auxiliary_eq hS, e, Operators.action]
      change _ = onSeries hS (fraction A j) _
      rw [map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_smul]
      exact map_smul (operatorSeries hS (basisSeed h.val)) _ _
    have reg (j : J) (h : L) : RegularOperator S (B j h) := by
      obtain ⟨N, D, one, e⟩ := fraction_regular hS A represented j
      refine ⟨a (A.kind j) h.val • N, D, one, ?_⟩
      rw [mul_smul_comm, e, MvPolynomial.coe_smul]
    have crit := (Operators.actionCriterion hS B reg c).mp (by simpa only [act] using rat)
    -- apply the separating functional to the coordinates
    have value (j : J) : ∑ h : L, a (A.kind j) h.val * ℓ (Finsupp.single h.val 1) = if A.kind j = τ₀ then 1 else 0 := by
      rw [← hℓ (A.kind j)]
      conv_rhs => rw [← Finsupp.sum_single (a (A.kind j)), Finsupp.sum, map_sum]
      rw [Finset.sum_coe_sort L fun h => a (A.kind j) h * ℓ (Finsupp.single h 1)]
      refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun j => (a (A.kind j)).support) (Finset.mem_univ j)) ?_).symm.trans ?_
      · intro h _ out
        rw [Finsupp.notMem_support_iff.mp out, zero_mul]
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have total := Submodule.sum_mem (Operators.polynomialRows S) fun (h : L) (_ : h ∈ Finset.univ) =>
      Submodule.smul_mem _ (ℓ (Finsupp.single h.val 1)) (crit h)
    convert total using 1
    simp only [B, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    have e : ∑ h : L, ℓ (Finsupp.single h.val 1) * (c j * a (A.kind j) h.val) = c j * if A.kind j = τ₀ then 1 else 0 := by
      rw [← value j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [e]
    split <;> simp
  · intro poly
    have split : (∑ j, c j • embeddedInput A j) =
        ∑ τ ∈ Finset.univ.image A.kind, operateRow hS (∑ j with A.kind j = τ, c j • fraction A j) (seedSeries τ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := A.kind) (t := Finset.univ.image A.kind) fun j hj => Finset.mem_image_of_mem _ hj]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = operatorSeries hS (seedSeries τ) _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_smul, auxiliary_eq hS, (Finset.mem_filter.mp hj).2]
      rfl
    rw [split]
    refine Submodule.sum_mem _ fun τ _ => ?_
    obtain ⟨P, hP⟩ := Operators.mem_polynomialRows.mp (poly τ)
    have allowed := seedSpaceAllowed (seedSeries_mem τ)
    rw [← hP, operateRow_polynomial hS P allowed.1]
    obtain ⟨-, N, D, r, -⟩ := allowedOp hS P allowed
    exact ⟨N, D, r⟩

/-- **Section 13**: "Distinct types are separate summands of the class space." If a combination of auxiliary series is a rational function, so is the part of each type. -/
theorem types_separate (hS : PrimeSet S) [Fintype J] (A : Data S J)
    (represented : RationalBands.representedWeights S hS A.kind A.c) (c : J → K) :
    (∑ j, c j • embeddedInput A j) ∈ rational ↔ ∀ τ, (∑ j with A.kind j = τ, c j • embeddedInput A j) ∈ rational := by
  constructor
  · intro rat τ
    have h := (combination_rational_iff hS A represented c).mp rat
    have part : (∑ j with A.kind j = τ, c j • embeddedInput A j) =
        ∑ j, (if A.kind j = τ then c j else 0) • embeddedInput A j := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split <;> simp
    rw [part, combination_rational_iff hS A represented]
    intro τ'
    by_cases e : τ' = τ
    · subst e
      refine (congrArg (· ∈ Operators.polynomialRows S) (Finset.sum_congr rfl fun j hj => ?_)).mpr (h τ')
      rw [ite_eq_left (Finset.mem_filter.mp hj).2]
    · rw [Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right fun u => e ((Finset.mem_filter.mp hj).2.symm.trans u), zero_smul]]
      exact Submodule.zero_mem _
  · intro h
    rw [← Finset.sum_fiberwise_of_maps_to (g := A.kind) (t := Finset.univ.image A.kind) fun j hj => Finset.mem_image_of_mem _ hj]
    exact Submodule.sum_mem _ fun τ _ => h τ

/-! ### Independence of the auxiliary classes -/

theorem finite_support_of_polynomial {B : RowRing S} (h : B ∈ Operators.polynomialRows S) :
    (Function.support fun a => MvPowerSeries.coeff a B).Finite := by
  obtain ⟨P, rfl⟩ := Operators.mem_polynomialRows.mp h
  refine P.support.finite_toSet.subset fun a ha => ?_
  exact MvPolynomial.mem_support_iff.mpr (by simpa only [Function.mem_support, MvPolynomial.coeff_coe] using ha)

/-- A combination of functions lies in a space `W` exactly when the combination of their classes modulo `W` is zero. -/
theorem combination_mem_iff {k X ι : Type*} [Field k] [Fintype ι] (W : Submodule k (X → k)) (v : ι → X → k) (c : ι → k) :
    (∑ i, c i • v i) ∈ W ↔ ∑ i, c i • W.mkQ (v i) = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul]

/-- **Section 13**: the auxiliary classes are linearly independent over `K` in `K((z))/K(z)`. Within each type the fractions are independent over `ℚ` modulo polynomials by their choice, hence
over `K`; and distinct types are separate summands. Uses: none. -/
theorem auxiliary_classes_independent (hS : PrimeSet S) [Fintype J] (A : Data S J)
    (represented : RationalBands.representedWeights S hS A.kind A.c) :
    LinearIndependent K fun j => cl (embeddedInput A j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc z
  have rat : (∑ j, c j • embeddedInput A j) ∈ rational := by
    refine (Submodule.Quotient.mk_eq_zero rational).mp ?_
    change cl (∑ j, c j • embeddedInput A j) = 0
    rw [map_sum]
    simpa only [map_smul] using hc
  have poly := (combination_rational_iff hS A represented c).mp rat (A.kind z)
  let F := RationalBands.fromWeights (RationalBands.primeIndex S hS) (RationalBands.typeRow A.kind A.c z)
  have overQ : LinearIndependent ℚ fun i => (CandidateI.Sections.polynomialCoefficients S ℚ).mkQ (F i) := by
    rw [Fintype.linearIndependent_iff]
    intro u hu
    by_contra nz
    have ne : u ≠ 0 := fun e => nz fun i => congrFun e i
    have fin : (Function.support fun a => MvPowerSeries.coeff a (RationalBands.linearCombination F u)).Finite := by
      exact (combination_mem_iff (CandidateI.Sections.polynomialCoefficients S ℚ) F u).mpr hu
    refine (represented z).1 u ne
      (∑ a ∈ fin.toFinset, MvPolynomial.monomial a (MvPowerSeries.coeff a (RationalBands.linearCombination F u))) ?_
    ext a
    simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    have read : (if a ∈ fin.toFinset then MvPowerSeries.coeff a (RationalBands.linearCombination F u) else 0) =
        MvPowerSeries.coeff a (RationalBands.linearCombination F u) := by
      by_cases mem : a ∈ fin.toFinset
      · rw [ite_eq_left mem]
      · rw [ite_eq_right mem]
        simpa [eq_comm] using mem
    refine read.trans ?_
    congr!
  have overK := CandidateI.Sections.polynomial_classes_extend (F := K) overQ
  have sum : (∑ i : {i // A.kind i = A.kind z}, c i.val • MvPowerSeries.map (algebraMap ℚ K) (F i)) =
      ∑ j with A.kind j = A.kind z, c j • fraction A j := by
    rw [Finset.sum_subtype (p := fun i => A.kind i = A.kind z) _ (fun j => by simp) fun j => c j • fraction A j]
    rfl
  have m : (∑ i : {i // A.kind i = A.kind z}, c i.val • MvPowerSeries.map (algebraMap ℚ K) (F i)) ∈
      CandidateI.Sections.polynomialCoefficients S K := by
    rw [sum]
    exact finite_support_of_polynomial poly
  exact Fintype.linearIndependent_iff.mp overK (fun i => c i.val)
    ((combination_mem_iff (CandidateI.Sections.polynomialCoefficients S K) (fun i => MvPowerSeries.map (algebraMap ℚ K) (F i)) _).mp m) ⟨z, rfl⟩

/-! ### The coefficient matrix of the original list -/

/-- **Section 13**: "In this basis the original functions have a coefficient matrix of rank `r`, up to rational functions regular in the disc." For a finite list `f` of solutions, over any finite sets
of primes, there is an auxiliary list: at least two primes, types and rational fractions as above, and the size condition (the fields of `AuxiliaryModel`). Its classes are independent over `K`, and there is a matrix `M` over `K` of rank
`r`, the dimension of the span of the classes of `f`, such that each `R_i = f_i - ∑_j M_{ij} u_j` is a rational function. At every embedding of `K` in a complete field, in particular at every place,
`R_i` is regular at the algebraic points of the unit disc. Uses: none. -/
theorem original_coordinates {I : Type} [Fintype I] (f : I → Series) (hf : ∀ i, f i ∈ I4Descenso.operatorSeries) :
    ∃ A : AuxiliaryModel f, (LinearIndependent K fun j => cl (embeddedInput A.data j)) ∧
      ∃ M : Matrix I A.J K, M.rank = classRank f ∧
        ∀ i, (f i - ∑ j, M i j • embeddedInput A.data j) ∈ rational ∧
          ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F) (α : K), ‖φ α‖ < 1 →
            ∃ x, RegularValue (f i - ∑ j, M i j • embeddedInput A.data j) α x := by
  obtain ⟨A⟩ := auxiliarySupply I f hf
  have ind := auxiliary_classes_independent A.prime A.data A.rational
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (A.spans i)
  refine ⟨A, ind, Matrix.of M, ?_, fun i => ?_⟩
  · rw [CandidateI.Sections.coefficient_matrix_rank ind, classRank]
    have e : (fun i => ∑ j, Matrix.of M i j • cl (embeddedInput A.data j)) = cl ∘ f := funext hM
    exact congrArg (fun x : I → Classes => Module.finrank K (Submodule.span K (Set.range x))) e
  · have rat : (f i - ∑ j, M i j • embeddedInput A.data j) ∈ rational := by
      refine (Submodule.Quotient.mk_eq_zero rational).mp ?_
      change cl (f i - ∑ j, M i j • embeddedInput A.data j) = 0
      rw [map_sub, map_sum, sub_eq_zero]
      simpa only [map_smul] using (hM i).symm
    refine ⟨rat, fun F _ _ φ α lt => ?_⟩
    have mem : (f i - ∑ j, M i j • embeddedInput A.data j) ∈ operatorSpace :=
      operatorSpace.sub_mem (hf i) (operatorSpace.sum_mem fun j _ => operatorSpace.smul_mem _ (A.solution j))
    have conv := Specialization.operatorConverges φ mem _ lt
    exact Specialization.regularAt φ rat conv.of_norm.hasSum conv

end
end CandidateI.Text.AuxiliaryList
