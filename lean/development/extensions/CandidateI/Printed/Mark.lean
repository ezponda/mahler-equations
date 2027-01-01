import ArticleOne.I4BaseMain

/-!
# The Pisot-Salem condition (PS): the test after Theorem 2.1, and Remark 2.2 (`singleplace`)

Article I, Section 2 (`operators.tex`, lines 164 to 193). Here `α ∈ K` with `0 < |α| < 1` in the
given complex embedding, and the places are those of `ℚ(α) = ℚ⟮α⟯`.

* `PisotSalem α e`: the display (PS) (`mark`) for the exponent `e`, as in
  `CandidateI.Principal.theorem_2_1_b`.
* `mark_test`: the test for (PS) without a specified exponent, both implications.
* `singleplace`: Remark 2.2, first sentence: (PS) holds with `e = 1` if and only if the given complex
  place is the only contracting place of `ℚ(α)`.
* `singleplace_further`: Remark 2.2, last sentence.
-/

set_option autoImplicit false

open ArticleI NumberField IntermediateField
open scoped ComplexConjugate Classical

noncomputable section
namespace CandidateI.Printed

/-- The condition (PS) of Theorem 2.1 (b) for the exponent `e`: `β_e = α^{-e}` is an algebraic
integer, and `|σ(β_e)| ≤ 1` for every embedding `σ` of `ℚ(β_e)` in `ℂ` with
`σ(β_e) ∉ {β_e, conj β_e}`. -/
def PisotSalem (α : K) (e : ℕ) : Prop :=
  IsIntegral ℤ ((embed α)⁻¹ ^ e) ∧
    ∀ σ : ℚ⟮(embed α)⁻¹ ^ e⟯ →ₐ[ℚ] ℂ,
      let b := σ (AdjoinSimple.gen ℚ ((embed α)⁻¹ ^ e))
      b ≠ (embed α)⁻¹ ^ e → b ≠ conj ((embed α)⁻¹ ^ e) → ‖b‖ ≤ 1

/-- The given complex realization of `ℚ(α)`. -/
def given (α : K) : ℚ⟮α⟯ →+* ℂ := embed.comp (algebraMap ℚ⟮α⟯ K)

theorem given_gen (α : K) : given α (AdjoinSimple.gen ℚ α) = embed α := rfl

theorem gen_ne_zero {α : K} (nz : α ≠ 0) : AdjoinSimple.gen ℚ α ≠ 0 :=
  fun z => nz (congrArg Subtype.val z)

theorem embedding_ext {α : K} {σ τ : ℚ⟮α⟯ →+* ℂ}
    (h : σ (AdjoinSimple.gen ℚ α) = τ (AdjoinSimple.gen ℚ α)) : σ = τ := by
  have e : σ.toRatAlgHom = τ.toRatAlgHom := by
    refine algHom_ext_of_eq_adjoin (F := ℚ) (S := ℚ⟮α⟯) (s := {α}) rfl fun x hx => ?_
    have ex : (⟨x, subset_adjoin ℚ {α} hx⟩ : ℚ⟮α⟯) = AdjoinSimple.gen ℚ α := Subtype.ext hx
    change σ ⟨x, _⟩ = τ ⟨x, _⟩
    rw [ex]
    exact h
  ext x
  exact AlgHom.congr_fun e x

/-- "`α⁻¹` is integral" says exactly that no finite place contracts `α`. -/
theorem integral_inv_iff {F : Type*} [Field F] [NumberField F] {x : F} (nz : x ≠ 0) :
    IsIntegral ℤ x⁻¹ ↔ ∀ v : FinitePlace F, ¬ v x < 1 := by
  constructor
  · exact fun h v => not_lt.mpr (I4Descenso.Mark.finiteNoncontracting nz h v)
  · intro h
    have mem : x⁻¹ ∈ (algebraMap (𝓞 F) F).range := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F
      intro v
      have one : FinitePlace.mk v x⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.mp (h (FinitePlace.mk v)))
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at one
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp (NNReal.coe_le_one.mp one)
    obtain ⟨z, hz⟩ := mem
    rw [← hz]
    exact RingOfIntegers.isIntegral_coe z

theorem integral_embed_iff {α : K} (e : ℕ) :
    IsIntegral ℤ ((embed α)⁻¹ ^ e) ↔ IsIntegral ℤ ((AdjoinSimple.gen ℚ α)⁻¹ ^ e) := by
  rw [← I4Descenso.Mark.integralAtInclusion (given α), map_pow, map_inv₀, given_gen]

/-- Every embedding of `ℚ(β_e)` in `ℂ` is the restriction of one of `ℚ(α)`. -/
theorem exists_extension (α : K) (e : ℕ) (σ : ℚ⟮(embed α)⁻¹ ^ e⟯ →ₐ[ℚ] ℂ) :
    ∃ τ : ℚ⟮α⟯ →+* ℂ,
      (τ (AdjoinSimple.gen ℚ α))⁻¹ ^ e = σ (AdjoinSimple.gen ℚ ((embed α)⁻¹ ^ e)) := by
  have image : embed (α⁻¹ ^ e) = (embed α)⁻¹ ^ e := by rw [map_pow, map_inv₀]
  have root : Polynomial.aeval (σ (AdjoinSimple.gen ℚ ((embed α)⁻¹ ^ e)))
      (minpoly ℚ (α⁻¹ ^ e)) = 0 := by
    rw [← minpoly.algebraMap_eq embed.injective (α⁻¹ ^ e),
      show algebraMap K ℂ (α⁻¹ ^ e) = (embed α)⁻¹ ^ e from image, Polynomial.aeval_algHom_apply,
      aeval_gen_minpoly, map_zero]
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (E := K) (K := ℂ)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) root
  refine ⟨φ.toRingHom.comp (algebraMap ℚ⟮α⟯ K), ?_⟩
  rw [← hφ, map_pow, map_inv₀]
  rfl

/-- From a large conjugate of `β_e` to a contracting embedding of `ℚ(α)`. -/
theorem contracting_of_large {α : K} (_nz : α ≠ 0) {e : ℕ} {τ : ℚ⟮α⟯ →+* ℂ}
    (h : 1 < ‖(τ (AdjoinSimple.gen ℚ α))⁻¹ ^ e‖) : ‖τ (AdjoinSimple.gen ℚ α)‖ < 1 := by
  by_contra hn
  have one : ‖(τ (AdjoinSimple.gen ℚ α))⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_lt.mp hn)
  rw [norm_pow] at h
  exact (pow_le_one₀ (norm_nonneg _) one).not_gt h

/-- (PS) in terms of the condition used in the development. -/
theorem condition_iff {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) {e : ℕ} (he : 1 ≤ e) :
    PisotSalem α e ↔ I4Descenso.MarkedPoint α e :=
  ⟨fun h => (I4Base.markedPoint_iff α e).mpr ⟨⟨nz, lt⟩, he, h.1, h.2⟩,
    fun h => ((I4Base.markedPoint_iff α e).mp h).2.2⟩

/-- **The test for (PS)** (Section 2, after Theorem 2.1). Let `α ∈ K`, `0 < |α| < 1`. Then (PS)
holds for some exponent `e ≥ 1` if and only if no finite place of `ℚ(α)` contracts `α` and each
conjugate of `α` of modulus less than one is a root of unity times `α` or `conj α`. -/
theorem mark_test {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    (∃ e : ℕ, 1 ≤ e ∧ PisotSalem α e) ↔
      (∀ v : FinitePlace ℚ⟮α⟯, ¬ v (AdjoinSimple.gen ℚ α) < 1) ∧
      ∀ σ : ℚ⟮α⟯ →+* ℂ, ‖σ (AdjoinSimple.gen ℚ α)‖ < 1 →
        ∃ ζ : ℂ, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) ∧
          (σ (AdjoinSimple.gen ℚ α) = ζ * embed α ∨
            σ (AdjoinSimple.gen ℚ α) = ζ * conj (embed α)) := by
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨(integral_inv_iff (gen_ne_zero nz)).mp
      (IsIntegral.of_pow he ((integral_embed_iff e).mp h.1)), fun σ hσ => ?_⟩
    obtain ⟨ζ, one, image⟩ := ((condition_iff nz lt he).mp h).image σ hσ
    exact ⟨ζ, ⟨e, he, one⟩, image⟩
  · rintro ⟨finite, rotations⟩
    choose ζ ord image using rotations
    choose m pos one using ord
    let n : (ℚ⟮α⟯ →+* ℂ) → ℕ := fun σ =>
      if h : ‖σ (AdjoinSimple.gen ℚ α)‖ < 1 then m σ h else 1
    have npos : ∀ σ, 0 < n σ := by
      intro σ
      by_cases h : ‖σ (AdjoinSimple.gen ℚ α)‖ < 1
      · simp only [n, dite_eq_left h, pos σ h]
      · simp only [n, dite_eq_right h, Nat.one_pos]
    let e : ℕ := ∏ σ, n σ
    have kills : ∀ σ (h : ‖σ (AdjoinSimple.gen ℚ α)‖ < 1), ζ σ h ^ e = 1 := by
      intro σ h
      have d : m σ h ∣ e := by
        have := Finset.dvd_prod_of_mem n (Finset.mem_univ σ)
        simpa only [n, dite_eq_left h] using this
      obtain ⟨c, hc⟩ := d
      rw [hc, pow_mul, one σ h, one_pow]
    refine ⟨e, Finset.prod_pos fun σ _ => npos σ, ?_, fun σ => ?_⟩
    · exact (integral_embed_iff e).mpr (((integral_inv_iff (gen_ne_zero nz)).mpr finite).pow e)
    · intro b h1 h2
      by_contra big
      obtain ⟨τ, hτ⟩ := exists_extension α e σ
      have small := contracting_of_large nz (e := e) (τ := τ) (by rw [hτ]; exact not_le.mp big)
      rcases image τ small with eq | eq
      · refine h1 ?_
        rw [show b = _ from hτ.symm, eq, mul_inv, mul_pow, inv_pow, kills τ small, inv_one, one_mul]
      · refine h2 ?_
        rw [show b = _ from hτ.symm, eq, mul_inv, mul_pow, inv_pow, kills τ small, inv_one,
          one_mul, map_pow, map_inv₀]

/-- **Remark 2.2** (`singleplace`), first sentence. Let `α ∈ K`, `0 < |α| < 1`. Condition (PS) holds
with `e = 1` if and only if the given complex place is the only contracting place of `ℚ(α)`:
a place `v` satisfies `|α|_v < 1` exactly when it is the given one. Here `I4Descenso.mag v x` is
`|x|_v`, at an infinite place (`Sum.inl`) or a finite one (`Sum.inr`). -/
theorem singleplace {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    PisotSalem α 1 ↔ ∀ v : I4Descenso.Place ℚ⟮α⟯,
      I4Descenso.mag v (AdjoinSimple.gen ℚ α) < 1 ↔ v = Sum.inl (InfinitePlace.mk (given α)) := by
  have self : I4Descenso.mag (Sum.inl (InfinitePlace.mk (given α))) (AdjoinSimple.gen ℚ α) < 1 := lt
  constructor
  · intro h v
    refine ⟨fun small => ?_, fun e => e ▸ self⟩
    have mark := (condition_iff nz lt le_rfl).mp h
    cases v with
    | inr v => exact absurd small (not_lt.mpr (mark.finite v))
    | inl v =>
      have small' : ‖v.embedding (AdjoinSimple.gen ℚ α)‖ < 1 := by
        rw [InfinitePlace.norm_embedding_eq]
        exact small
      congr 1
      rw [← InfinitePlace.mk_embedding v, InfinitePlace.mk_eq_iff]
      rcases mark.image_one v.embedding small' with eq | eq
      · exact Or.inl (embedding_ext eq)
      · refine Or.inr (embedding_ext ?_)
        change conj (v.embedding (AdjoinSimple.gen ℚ α)) = embed α
        have eq' : v.embedding (AdjoinSimple.gen ℚ α) = conj (embed α) := eq
        rw [eq', Complex.conj_conj]
  · intro h
    refine ⟨?_, fun σ => ?_⟩
    · refine (integral_embed_iff 1).mpr
        (((integral_inv_iff (gen_ne_zero nz)).mpr fun v small => ?_).pow 1)
      exact Sum.inr_ne_inl ((h (Sum.inr v)).mp small)
    · intro b h1 h2
      by_contra big
      obtain ⟨τ, hτ⟩ := exists_extension α 1 σ
      have small := contracting_of_large nz (e := 1) (τ := τ) (by rw [hτ]; exact not_le.mp big)
      have place := Sum.inl_injective ((h (Sum.inl (InfinitePlace.mk τ))).mp small)
      have hb : b = (τ (AdjoinSimple.gen ℚ α))⁻¹ ^ 1 := hτ.symm
      rcases InfinitePlace.mk_eq_iff.mp place with eq | eq
      · exact h1 (by rw [hb, eq, given_gen])
      · refine h2 ?_
        have ec : conj (τ (AdjoinSimple.gen ℚ α)) = embed α :=
          RingHom.congr_fun eq (AdjoinSimple.gen ℚ α)
        rw [hb, ← ec, map_pow, map_inv₀, Complex.conj_conj]

/-- **Remark 2.2** (`singleplace`), last sentence: an embedding `σ` of `ℚ(α)` with
`σ(α) = ζα ∉ {α, conj α}` and `ζ^e = 1` gives a further contracting place. -/
theorem singleplace_further {α : K} (lt : ‖embed α‖ < 1) {e : ℕ} (he : 1 < e) {ζ : ℂ}
    (one : ζ ^ e = 1) (σ : ℚ⟮α⟯ →+* ℂ) (image : σ (AdjoinSimple.gen ℚ α) = ζ * embed α)
    (h1 : σ (AdjoinSimple.gen ℚ α) ≠ embed α) (h2 : σ (AdjoinSimple.gen ℚ α) ≠ conj (embed α)) :
    InfinitePlace.mk σ ≠ InfinitePlace.mk (given α) ∧
      InfinitePlace.mk σ (AdjoinSimple.gen ℚ α) < 1 := by
  constructor
  · intro same
    rcases InfinitePlace.mk_eq_iff.mp same with eq | eq
    · exact h1 (RingHom.congr_fun eq _)
    · refine h2 ?_
      have ec : conj (σ (AdjoinSimple.gen ℚ α)) = embed α :=
        RingHom.congr_fun eq (AdjoinSimple.gen ℚ α)
      rw [← ec, Complex.conj_conj]
  · rw [InfinitePlace.apply, image, norm_mul, Complex.norm_eq_one_of_pow_eq_one one (by omega),
      one_mul]
    exact lt

end CandidateI.Printed
