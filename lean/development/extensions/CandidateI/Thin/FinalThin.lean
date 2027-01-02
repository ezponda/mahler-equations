import CandidateI.Thin.FinalTransfer
import ArticleOne.I4ContactoAffineRank
import ArticleOne.I4ContactoAffineDegree

/-!
# Theorem `thin` (finite trace) of Article I: the assembly

Article I, `papers/I/thin.tex`, "Proof of Theorem `thin`(a) and (b)" and "Proof of
Theorem `thin`(c)".

* `Reduction`: the data of the reduction (a sublist whose classes form a basis, with the affine
  relations `y = b + A₀ y₀`; the adapted basis with `y₀ = T' ξ`, `T'` invertible).
* `Reduction.total`: the substitution `R ↦ R₂`; it does not kill a polynomial outside the ideal
  (`total_ne_zero`) and `R₂(ξ) = R(y)` (`total_eval`).
* `bound_from_adapted`: (b) and (c) from the lower bound for nonzero integral polynomials at `ξ`.
* `partA_from_adapted`: (a).
* `thin_ac : TransferBoundHypothesis → Theorem92AC` (no Lemma `ev`) and
  `thin : TransferBoundHypothesis → (∀ S, PrimeSet S → MinimalSumsHypothesis S) → Theorem92`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators MvPolynomial Finset NumberField
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

/-- A polynomial over `K` with coefficients in `E` comes from `E`. -/
theorem lift_poly {J : Type} (E : IntermediateField ℚ K) (P : MvPolynomial J K)
    (h : ∀ m, P.coeff m ∈ E) : ∃ P' : MvPolynomial J E, MvPolynomial.map (algebraMap E K) P' = P := by
  refine ⟨∑ m ∈ P.support, monomial m (⟨P.coeff m, h m⟩ : E), ?_⟩
  simp only [map_sum, map_monomial]
  exact P.support_sum_monomial_coeff

/-- The data of the reduction from the list to the adapted basis. -/
structure Reduction {I : Type} [Fintype I] {F : Type} [NormedField F] (φ : K →+* F)
    (f : I → Series) (α : K) (y : I → F) (J : Type) [Fintype J] (ξ : J → F) where
  B₀ : Finset I
  basis : AffineClassBasis f α B₀
  T : J → ↥B₀ → K
  T' : ↥B₀ → J → K
  inv : ∀ b b', ∑ j, T' b j * T j b' = if b = b' then 1 else 0
  value : ∀ i, Absolute φ (φ α) (f i) (y i)
  link : ∀ b : ↥B₀, y b.val = ∑ j, φ (T' b j) * ξ j

namespace Reduction
variable {I : Type} [Fintype I] {F : Type} [NormedField F] [CompleteSpace F] {φ : K →+* F}
  {f : I → Series} {α : K} {y : I → F} {J : Type} [Fintype J] {ξ : J → F}
  (D : Reduction φ f α y J ξ)

/-- `Y₀ = T' Y`. -/
def lin (b : ↥D.B₀) : MvPolynomial J K := ∑ j, C (D.T' b j) * X j

/-- `Y_i = b_i + Σ (A₀)_{ib} Y_{0,b}` with `Y₀ = T' Y`. -/
def row (i : I) : MvPolynomial J K := aeval D.lin (D.basis.row i)

/-- The substitution `R ↦ R₂`. -/
def total : MvPolynomial I K →ₐ[K] MvPolynomial J K := aeval D.row

omit [CompleteSpace F] in
theorem total_eq (P : MvPolynomial I K) : D.total P = aeval D.lin (D.basis.substitute P) := by
  have : D.total = (aeval D.lin).comp D.basis.substitute := by
    apply algHom_ext
    intro i
    simp [total, row, AffineClassBasis.substitute]
  rw [this]
  rfl

omit [CompleteSpace F] in
/-- The linear substitution is injective, because `T'` is invertible. -/
theorem lin_injective : Function.Injective (aeval D.lin : MvPolynomial ↥D.B₀ K →ₐ[K] _) := by
  let back (j : J) : MvPolynomial ↥D.B₀ K := ∑ b, C (D.T j b) * X b
  have h : (aeval back).comp (aeval D.lin) = AlgHom.id K (MvPolynomial ↥D.B₀ K) := by
    apply algHom_ext
    intro b
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, lin, map_sum, map_mul, aeval_C,
      algebraMap_eq, back, mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc, ← C_mul, ← sum_mul, ← map_sum C, D.inv]
    simp
  intro P Q e
  have := congrArg (aeval back) e
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, h] at this

omit [CompleteSpace F] in
theorem lin_eval (P : MvPolynomial ↥D.B₀ K) :
    eval₂Hom φ ξ (aeval D.lin P) = eval₂Hom φ (fun b : ↥D.B₀ => y b.val) P := by
  let _ : Algebra K F := φ.toAlgebra
  have h : (aeval ξ).comp (aeval D.lin) =
      (aeval (fun b : ↥D.B₀ => y b.val) : MvPolynomial ↥D.B₀ K →ₐ[K] F) := by
    apply algHom_ext
    intro b
    simp only [AlgHom.comp_apply, aeval_X, lin, map_sum, map_mul, aeval_C]
    exact (D.link b).symm
  exact DFunLike.congr_fun h P

/-- `R₂(ξ) = R(y)`. -/
theorem total_eval (P : MvPolynomial I K) :
    eval₂Hom φ ξ (D.total P) = eval₂Hom φ y P := by
  rw [total_eq, lin_eval]
  exact D.basis.evaluatedSubstitute φ y (fun i => (D.value i).1) (fun i => (D.value i).2) P

omit [CompleteSpace F] in
/-- A polynomial outside the ideal of the affine forms has a nonzero image. -/
theorem total_ne_zero {P : MvPolynomial I K} (h : P ∉ Ideal.span (generators f α)) :
    D.total P ≠ 0 := by
  rw [total_eq]
  intro z
  exact D.basis.substitute_ne_zero h (D.lin_injective (z.trans (map_zero _).symm))

omit [CompleteSpace F] in
theorem row_degree (i : I) : (D.row i).totalDegree ≤ 1 := by
  refine (AffineClassBasis.degreeSubstitution D.lin (fun b => ?_) _).trans (D.basis.rowDegree i)
  refine totalDegree_finsetSum_le fun j _ => ?_
  exact (totalDegree_mul _ _).trans (by simp)

end Reduction

/-! ### From integral polynomials at `ξ` to polynomials over a number field -/

section Transport
variable {I J : Type} [Fintype I] {F : Type} [NormedField F] (φ : K →+* F) (ξ : J → F)

omit [Fintype I] in
/-- The integral polynomial `R₀` attached to `R`: nonzero, of controlled degree, with
`R₀(ξ) = a R₂(ξ)`. -/
theorem transport {E₀ E : IntermediateField ℚ K} [NumberField E₀] [NumberField E] (le : E₀ ≤ E)
    (q : I → MvPolynomial J K) (q' : I → MvPolynomial J E)
    (hq : ∀ i, MvPolynomial.map (algebraMap E K) (q' i) = q i) (deg : ∀ i, (q i).totalDegree ≤ 1)
    (R : MvPolynomial I E₀) {a : ℕ} (ha : 0 < a) {R₀ : MvPolynomial J (𝓞 E)}
    (h : MvPolynomial.map (algebraMap (𝓞 E) E) R₀ =
      C (a : E) * eval₂Hom (C.comp (IntermediateField.inclusion le).toRingHom) q' R)
    (ne : aeval q (MvPolynomial.map (algebraMap E₀ K) R) ≠ 0) :
    R₀ ≠ 0 ∧ R₀.totalDegree ≤ R.totalDegree ∧
      evalInt φ ξ R₀ = (a : F) * eval₂Hom φ ξ (aeval q (MvPolynomial.map (algebraMap E₀ K) R)) := by
  have key : MvPolynomial.map ((algebraMap E K).comp (algebraMap (𝓞 E) E)) R₀ =
      C (a : K) * aeval q (MvPolynomial.map (algebraMap E₀ K) R) := by
    rw [← MvPolynomial.map_map, h, map_mul, map_C, map_natCast]
    congr 1
    have e : (MvPolynomial.map (algebraMap E K)).comp
        (eval₂Hom (C.comp (IntermediateField.inclusion le).toRingHom) q') =
        ((aeval q : MvPolynomial I K →ₐ[K] MvPolynomial J K) : MvPolynomial I K →+* _).comp
          (MvPolynomial.map (algebraMap E₀ K)) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply, eval₂Hom_C, map_C, RingHom.coe_coe, aeval_C, algebraMap_eq]
        rfl
      · intro i
        simp [hq]
    exact DFunLike.congr_fun e R
  have ca : (C (a : K) : MvPolynomial J K) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact_mod_cast ha.ne'
  have inj : Function.Injective ((algebraMap E K).comp (algebraMap (𝓞 E) E)) :=
    (algebraMap E K).injective.comp RingOfIntegers.coe_injective
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at key
    exact mul_ne_zero ca ne key.symm
  · have e1 : R₀.totalDegree =
        (MvPolynomial.map ((algebraMap E K).comp (algebraMap (𝓞 E) E)) R₀).totalDegree := by
      unfold totalDegree
      rw [support_map_of_injective _ inj]
    rw [e1, key]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (AffineClassBasis.degreeSubstitution q deg _).trans
      (Finset.sup_mono (support_map_subset _ _))
  · have e2 : evalInt φ ξ R₀ = eval₂Hom φ ξ
        (MvPolynomial.map ((algebraMap E K).comp (algebraMap (𝓞 E) E)) R₀) := by
      rw [eval₂Hom_map_hom]
      rfl
    rw [e2, key, map_mul, eval₂Hom_C, map_natCast]

/-- The coefficients of finitely many polynomials over `K` lie in a number field containing a
given one. -/
theorem common_field [Fintype J] (E₀ : IntermediateField ℚ K) [NumberField E₀]
    (q : I → MvPolynomial J K) : ∃ (E' : IntermediateField ℚ K) (_ : NumberField E'), E₀ ≤ E' ∧
      ∀ i m, (q i).coeff m ∈ E' := by
  let s : Finset K := univ.biUnion fun i => (q i).support.image (q i).coeff
  obtain ⟨L, nf, sub⟩ := I4Contacto.commonField s
  have : FiniteDimensional ℚ (E₀ ⊔ L : IntermediateField ℚ K) :=
    IntermediateField.finiteDimensional_sup E₀ L
  refine ⟨E₀ ⊔ L, ⟨⟩, le_sup_left, fun i m => ?_⟩
  by_cases h : m ∈ (q i).support
  · exact (le_sup_right : L ≤ E₀ ⊔ L)
      (sub (mem_coe.mpr (mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ h⟩)))
  · rw [notMem_support_iff.mp h]
    exact zero_mem _

/-- **The transfer to polynomials over `E₀`**: from the lower bound at `ξ` to the bound for the
polynomials whose image under a fixed substitution of degree one is nonzero. -/
theorem bound_substitute [Fintype J] {s : ℝ} (hs : 1 ≤ s) (hb : AdaptedBound φ ξ s)
    (q : I → MvPolynomial J K) (deg : ∀ i, (q i).totalDegree ≤ 1) (u : ℕ) (hu : 1 ≤ u)
    (E₀ : IntermediateField ℚ K) [NumberField E₀] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
      aeval q (MvPolynomial.map (algebraMap E₀ K) R) ≠ 0 →
      eval₂Hom φ ξ (aeval q (MvPolynomial.map (algebraMap E₀ K) R)) ≠ 0 ∧
        Real.posLog ‖eval₂Hom φ ξ (aeval q (MvPolynomial.map (algebraMap E₀ K) R))‖⁻¹ ≤
          M * (1 + haff R) ^ s := by
  obtain ⟨E', nf', le', mem⟩ := common_field E₀ q
  obtain ⟨E, nf, le, M₁, hM₁, bd⟩ := hb u hu E'
  choose q' hq' using fun i => lift_poly E (q i) fun m => le (mem i m)
  obtain ⟨M₃, hM₃, cl⟩ := clear_substitute (IntermediateField.inclusion (le'.trans le)).toRingHom q' u
  refine ⟨M₁ * (1 + M₃) ^ s + M₃, by positivity, fun R du ne => ?_⟩
  obtain ⟨a, R₀, pa, hR₀, la, le₀⟩ := cl R du
  obtain ⟨t1, t2, t3⟩ := transport φ ξ (le'.trans le) q q' hq' deg R pa hR₀ ne
  have b := bd R₀ t1 (t2.trans du)
  set w := eval₂Hom φ ξ (aeval q (MvPolynomial.map (algebraMap E₀ K) R))
  have h0 := haff_nonneg R
  have l0 := ell_nonneg R₀
  rw [t3, norm_mul] at b
  have wne : w ≠ 0 := by
    intro z
    rw [z, norm_zero, mul_zero] at b
    exact absurd b (not_le.mpr (Real.exp_pos _))
  have wpos : 0 < ‖w‖ := norm_pos_iff.mpr wne
  have apos : (0 : ℝ) < a := by exact_mod_cast pa
  have na : ‖(a : F)‖ ≤ a := by
    have := Nat.norm_cast_le (α := F) a
    simpa using this
  have b2 : Real.exp (-(M₁ * (1 + ell R₀) ^ s)) ≤ a * ‖w‖ :=
    b.trans (mul_le_mul_of_nonneg_right na wpos.le)
  have b3 : -(M₁ * (1 + ell R₀) ^ s) ≤ Real.log a + Real.log ‖w‖ := by
    have := Real.log_le_log (Real.exp_pos _) b2
    rwa [Real.log_exp, Real.log_mul apos.ne' wpos.ne'] at this
  have one : 1 + haff R ≤ (1 + haff R) ^ s := by
    conv_lhs => rw [← Real.rpow_one (1 + haff R)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hs
  have b4 : (1 + ell R₀) ^ s ≤ (1 + M₃) ^ s * (1 + haff R) ^ s := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    refine Real.rpow_le_rpow (by linarith) ?_ (by linarith)
    nlinarith
  refine ⟨wne, ?_⟩
  rw [Real.posLog, Real.log_inv]
  refine max_le (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)) ?_
  calc -Real.log ‖w‖ ≤ M₁ * (1 + ell R₀) ^ s + Real.log a := by linarith
    _ ≤ M₁ * ((1 + M₃) ^ s * (1 + haff R) ^ s) + M₃ * (1 + haff R) ^ s :=
        add_le_add (mul_le_mul_of_nonneg_left b4 hM₁)
          (la.trans (mul_le_mul_of_nonneg_left one hM₃))
    _ = _ := by ring

/-- A lower bound at `ξ` implies that no nonzero polynomial over `K` vanishes at `ξ`. -/
theorem nonvanishing [Fintype J] {s : ℝ} (hs : 1 ≤ s) (hb : AdaptedBound φ ξ s)
    (P : MvPolynomial J K) (ne : P ≠ 0) : eval₂Hom φ ξ P ≠ 0 := by
  have : NumberField (⊥ : IntermediateField ℚ K) := ⟨⟩
  obtain ⟨E₀, nf, -, mem⟩ := common_field (I := Unit) (⊥ : IntermediateField ℚ K) fun _ => P
  obtain ⟨P', hP'⟩ := lift_poly E₀ P fun m => mem () m
  obtain ⟨M, -, h⟩ := bound_substitute φ ξ hs hb X (fun i => (totalDegree_X i).le)
    (max 1 P'.totalDegree) (le_max_left _ _) E₀
  have := (h P' (le_max_right _ _) (by rw [hP', aeval_X_left_apply]; exact ne)).1
  rwa [hP', aeval_X_left_apply] at this

end Transport

/-! ### The three assertions for a list -/

section List
variable {I : Type} [Fintype I] {F : Type} [NormedField F] [CompleteSpace F] {φ : K →+* F}
  {f : I → Series} {α : K} {y : I → F} {J : Type} [Fintype J] {ξ : J → F}

/-- (b) and (c), for the ideal generated by the affine forms. -/
theorem bound_from_adapted (D : Reduction φ f α y J ξ) {s : ℝ} (hs : 1 ≤ s)
    (hb : AdaptedBound φ ξ s) (u : ℕ) (hu : 1 ≤ u) (E₀ : IntermediateField ℚ K) [NumberField E₀] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
      MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (generators f α) →
      evalAt φ y R ≠ 0 ∧ Real.posLog ‖evalAt φ y R‖⁻¹ ≤ M * (1 + haff R) ^ s := by
  obtain ⟨M, hM, h⟩ := bound_substitute φ ξ hs hb D.row D.row_degree u hu E₀
  refine ⟨M, hM, fun R du out => ?_⟩
  have e : evalAt φ y R = eval₂Hom φ ξ (aeval D.row (MvPolynomial.map (algebraMap E₀ K) R)) := by
    refine Eq.trans ?_ (D.total_eval _).symm
    rw [eval₂Hom_map_hom]
    rfl
  rw [e]
  exact h R du (D.total_ne_zero out)

/-- (a): the transcendence degree and the ideal of relations. -/
theorem partA_from_adapted (D : Reduction φ f α y J ξ) {s : ℝ} (hs : 1 ≤ s)
    (hb : AdaptedBound φ ξ s) : I4Descenso.Specialization.RankAndIdeal φ f α y := by
  refine D.basis.evaluatedRankAndIdeal φ y (fun i => (D.value i).1) (fun i => (D.value i).2) ?_
  intro _
  refine algebraicIndependent_iff.mpr fun P hP => ?_
  by_contra ne
  refine nonvanishing φ ξ hs hb (aeval D.lin P) (fun z => ne (D.lin_injective
    (z.trans (map_zero _).symm))) ?_
  rw [D.lin_eval]
  exact hP

end List

/-- The reduction of a list with finite trace to an adapted list. -/
theorem reduction_exists {S : Alphabet} (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K}
    (lt : ‖φ α‖ < 1) (y : I → F) (hy : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i)) :
    ∃ (S' : Alphabet) (hs' : PrimeSet S') (hpS : p ∈ S') (a r : ℕ)
      (B : Fin a ⊕ Fin r → L → RowRing S'), Adapted hs' p B ∧
      (Fam.limSupport S' (listSupport B) ∩ {y | y ⟨p, hpS⟩ = 0}).Finite ∧
      Nonempty (Reduction φ (fun i => action hs (A i)) α y (Fin a ⊕ Fin r)
        (values51 φ α fun j => action hs' (B j))) := by
  obtain ⟨B₀, ⟨basis⟩⟩ := chooseAffineBasis hs (solutions hs A reg) φ lt
  obtain ⟨S', hs', hpS, a, r, B, T, T', ad, inv, link, fin'⟩ :=
    adapted_exists hs A reg hp fin B₀ basis.independent
  refine ⟨S', hs', hpS, a, r, B, ad, fin', ⟨⟨B₀, basis, T, T', inv, hy, fun b => ?_⟩⟩⟩
  have h1 := I4Descenso.Specialization.linearSum φ
    (hasValues51 hs' (solutions hs' B ad.regular) φ lt) (T' b)
  have e : (∑ j, T' b j • (fun j => action hs' (B j)) j) = action hs (A b.val) := link b
  rw [e] at h1
  exact (hy b.val).1.unique h1

/-- **Theorem `thin`(a), (c)**: from the conclusion of Lemma `thintransfer` for adapted lists,
without Lemma `ev`. -/
theorem thin_ac (transfer : TransferBoundHypothesis) : Theorem92AC := by
  intro S hs L I _ A reg p hp fin E₁ _ _ v φ α nz lt y hy
  obtain ⟨S', hs', hpS, a, r, B, ad, fin', ⟨D⟩⟩ := reduction_exists hs A reg hp fin φ lt y hy
  have ideal := idealForms_eq hs A reg α
  constructor
  · obtain ⟨rank, ker⟩ := partA_from_adapted D (by norm_num)
      (adapted_c hs' hpS ad fin' v φ nz lt transfer one_pos le_rfl)
    refine ⟨rank.trans (congrArg (Nat.cast (R := Cardinal)) (actionRank hs A reg)), ?_⟩
    rw [ideal]
    exact ker
  · intro u hu E₀ _ ε hε
    have m0 : 0 < min ε 1 := lt_min hε one_pos
    obtain ⟨M, hM, h⟩ := bound_from_adapted D (s := 1 + min ε 1) (by linarith)
      (adapted_c hs' hpS ad fin' v φ nz lt transfer m0 (min_le_right _ _)) u hu E₀
    refine ⟨M, fun R du out => ?_⟩
    have out' : MvPolynomial.map (algebraMap E₀ K) R ∉
        Ideal.span (generators (fun i => action hs (A i)) α) := by
      rw [← ideal]
      exact out
    obtain ⟨h1, h2⟩ := h R du out'
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [haff_nonneg R])
      (by linarith [min_le_left ε 1])

/-- **Theorem `thin`**, assertions (a), (b) and (c): from the conclusion of Lemma `thintransfer`
for adapted lists, and Lemma `ev` (used only for (b)). -/
theorem thin (transfer : TransferBoundHypothesis)
    (hev : ∀ S : Alphabet, PrimeSet S → MinimalSumsHypothesis S) : Theorem92 := by
  intro S hs L I _ A reg p hp fin E₁ _ _ v φ α nz lt y hy
  obtain ⟨hA, hC⟩ := thin_ac transfer S hs L I A reg p hp fin E₁ v φ α nz lt y hy
  refine ⟨hA, ?_, hC⟩
  obtain ⟨S', hs', hpS, a, r, B, ad, fin', ⟨D⟩⟩ := reduction_exists hs A reg hp fin φ lt y hy
  intro u hu E₀ _
  obtain ⟨M, -, h⟩ := bound_from_adapted D (s := 1) le_rfl
    (adapted_b hs' hpS ad fin' v φ nz lt transfer (hev S' hs')) u hu E₀
  refine ⟨M, fun R du out => ?_⟩
  have := h R du (by rw [← idealForms_eq hs A reg α]; exact out)
  rwa [Real.rpow_one] at this

end
end CandidateI.Thin.Final
