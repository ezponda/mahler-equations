import CandidateI.Thin.ArithCount2

/-!
# The box count of the first condition of Lemma `shortmultiple` (Article I-R9)

Printed (construction step of the proof of Lemma `transfer`, used in Lemma `thintransfer`):
the values `Ψ(P) - R_0 V` are polynomials of total degree `≤ 2d` in `t` variables with
coefficients in `𝓞_E` of house `≤ X`; writing each coefficient in an integral basis, their
number is at most `(2cX + 1)^{e binom(t+2d, t)}`, `e = [E:ℚ]`.

* `card_monomials_le`: at most `binom(|σ| + D, D)` monomials of degree `≤ D` (stars and bars,
  through `Sym (Option σ) D`).
* `box_card_le`: a finite set of polynomials over `E` of total degree `≤ D` with integral
  coefficients of house `≤ X` has at most `(2cX+1)^{e binom(|σ|+D, D)}` elements, `c` depending
  on `E` only (Mathlib's `basis_repr_norm_le_const_mul_house`).
* `box_log_le`: the same in logarithmic form.
-/

set_option autoImplicit false
open Real Finset NumberField Module

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

/-- At most `binom(|σ| + D, D)` monomials of degree `≤ D`. -/
theorem card_monomials_le {σ : Type*} [Fintype σ] (D : ℕ) (Mon : Finset (σ →₀ ℕ))
    (h : ∀ m ∈ Mon, (m.sum fun _ e => e) ≤ D) : Mon.card ≤ (Fintype.card σ + D).choose D := by
  let g : Mon → Sym (Option σ) D := fun m =>
    Sym.mk ((Finsupp.toMultiset (m : σ →₀ ℕ)).map some +
        Multiset.replicate (D - ((m : σ →₀ ℕ).sum fun _ e => e)) none) (by
      rw [Multiset.card_add, Multiset.card_map, Finsupp.card_toMultiset, Multiset.card_replicate]
      have := h m m.2
      change ((m : σ →₀ ℕ).sum fun _ e => e) + _ = D
      omega)
  have hg : Function.Injective g := by
    intro m₁ m₂ e
    have e' : (Finsupp.toMultiset (m₁ : σ →₀ ℕ)).map some + Multiset.replicate _ none =
        (Finsupp.toMultiset (m₂ : σ →₀ ℕ)).map some + Multiset.replicate _ none :=
      congrArg Subtype.val e
    apply Subtype.ext
    ext i
    have hc := congrArg (Multiset.count (some i)) e'
    simp only [Multiset.count_add, Multiset.count_map_eq_count' _ _ (Option.some_injective σ),
      Finsupp.count_toMultiset, Multiset.count_replicate, reduceCtorEq, ↓reduceIte,
      add_zero] at hc
    exact hc
  have hle := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card σ + 1 + D - 1 = Fintype.card σ + D by omega] at hle
  exact hle

/-- **The box count.** -/
theorem box_card_le (E : Type*) [Field E] [NumberField E] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {σ : Type*} [Fintype σ] (D : ℕ) (X : ℝ), 0 ≤ X →
      ∀ P : Finset (MvPolynomial σ E),
        (∀ f ∈ P, f.totalDegree ≤ D ∧ ∀ m, IsIntegral ℤ (f.coeff m) ∧ house (f.coeff m) ≤ X) →
        (P.card : ℝ) ≤ (2 * c * X + 1) ^ (finrank ℚ E * (Fintype.card σ + D).choose D) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (y : 𝓞 E) (i : E →+* ℂ),
      ‖(((integralBasis E).reindex (equivReindex E).symm).repr y i : ℂ)‖ ≤
        c * house (algebraMap (𝓞 E) E y) :=
    ⟨_, house.basis_repr_norm_le_const_mul_house E⟩
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro σ _ D X hX P hP
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  set Bz : ℤ := ⌊c' * X⌋ with hBz
  have hBz0 : 0 ≤ Bz := Int.floor_nonneg.mpr (mul_nonneg hc'0 hX)
  set Mon : Finset (σ →₀ ℕ) := P.biUnion fun f => f.support with hMon
  -- integer coordinates in the integral basis
  have hint : ∀ f ∈ P, ∀ (m : σ →₀ ℕ) (i : E →+* ℂ), ∃ z : ℤ, |(z : ℝ)| ≤ c' * X ∧
      ((integralBasis E).reindex (equivReindex E).symm).repr (f.coeff m) i = z := by
    intro f hf m i
    obtain ⟨hI, hH⟩ := (hP f hf).2 m
    let y : 𝓞 E := ⟨f.coeff m, (mem_integralClosure_iff ℤ E).mpr hI⟩
    have hq : ((integralBasis E).reindex (equivReindex E).symm).repr (f.coeff m) i =
        (((RingOfIntegers.basis E).repr y ((equivReindex E).symm.symm i) : ℤ) : ℚ) := by
      rw [show f.coeff m = algebraMap (𝓞 E) E y from rfl, Basis.repr_reindex_apply,
        integralBasis_repr_apply, eq_intCast]
    refine ⟨(RingOfIntegers.basis E).repr y ((equivReindex E).symm.symm i), ?_, hq⟩
    have h1 : ‖(((integralBasis E).reindex (equivReindex E).symm).repr (f.coeff m) i : ℂ)‖ ≤
        c * house (f.coeff m) := hc y i
    rw [Complex.norm_ratCast, hq, Rat.cast_intCast] at h1
    refine h1.trans ?_
    exact mul_le_mul (le_max_left _ _) hH (house_nonneg _) hc'0
  let Φ : MvPolynomial σ E → (↥Mon × (E →+* ℂ) → ℤ) := fun f k =>
    ⌊((integralBasis E).reindex (equivReindex E).symm).repr (f.coeff (k.1 : σ →₀ ℕ)) k.2⌋
  have hmaps : ∀ f ∈ P, Φ f ∈ Fintype.piFinset (fun _ : ↥Mon × (E →+* ℂ) => Icc (-Bz) Bz) := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro k
    obtain ⟨z, hzb, hz⟩ := hint f hf k.1 k.2
    have hΦ : Φ f k = z := by
      change ⌊((integralBasis E).reindex (equivReindex E).symm).repr
        (f.coeff (k.1 : σ →₀ ℕ)) k.2⌋ = z
      rw [hz, Int.floor_intCast]
    rw [hΦ, mem_Icc]
    obtain ⟨h2, h1⟩ := abs_le.mp hzb
    constructor
    · have : -z ≤ Bz := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h1
  have hinj : Set.InjOn Φ (P : Set (MvPolynomial σ E)) := by
    intro f hf g hg e
    ext m
    by_cases hm : m ∈ Mon
    · apply ((integralBasis E).reindex (equivReindex E).symm).repr.injective
      ext i
      obtain ⟨z, -, hz⟩ := hint f hf m i
      obtain ⟨w, -, hw⟩ := hint g hg m i
      have h1 := congrFun e (⟨m, hm⟩, i)
      have h2 : z = w := by
        change ⌊((integralBasis E).reindex (equivReindex E).symm).repr (f.coeff m) i⌋ =
          ⌊((integralBasis E).reindex (equivReindex E).symm).repr (g.coeff m) i⌋ at h1
        rw [hz, hw, Int.floor_intCast, Int.floor_intCast] at h1
        exact h1
      rw [hz, hw, h2]
    · have hf0 : f.coeff m = 0 := by
        by_contra h
        exact hm (mem_biUnion.mpr ⟨f, hf, MvPolynomial.mem_support_iff.mpr h⟩)
      have hg0 : g.coeff m = 0 := by
        by_contra h
        exact hm (mem_biUnion.mpr ⟨g, hg, MvPolynomial.mem_support_iff.mpr h⟩)
      rw [hf0, hg0]
  have hcard := Finset.card_le_card_of_injOn Φ (fun f hf => hmaps f hf) hinj
  rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_prod,
    Fintype.card_coe, NumberField.Embeddings.card] at hcard
  have hMon_le : Mon.card ≤ (Fintype.card σ + D).choose D := by
    refine card_monomials_le D Mon fun m hm => ?_
    obtain ⟨f, hf, hmf⟩ := mem_biUnion.mp hm
    exact (MvPolynomial.le_totalDegree hmf).trans (hP f hf).1
  have hbase : (((Bz + 1 - -Bz).toNat : ℕ) : ℝ) = 2 * (Bz : ℝ) + 1 := by
    have h := Int.toNat_of_nonneg (show 0 ≤ Bz + 1 - -Bz by omega)
    have h2 : ((((Bz + 1 - -Bz).toNat : ℕ) : ℤ) : ℝ) = ((Bz + 1 - -Bz : ℤ) : ℝ) := by rw [h]
    push_cast at h2
    linarith
  have hBzX : (Bz : ℝ) ≤ c' * X := Int.floor_le _
  have hone : (1 : ℝ) ≤ 2 * c' * X + 1 := by nlinarith
  calc (P.card : ℝ) ≤ (((Bz + 1 - -Bz).toNat ^ (Mon.card * finrank ℚ E) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = (2 * (Bz : ℝ) + 1) ^ (Mon.card * finrank ℚ E) := by rw [Nat.cast_pow, hbase]
    _ ≤ (2 * c' * X + 1) ^ (Mon.card * finrank ℚ E) := by
        have h0 : (0 : ℝ) ≤ Bz := by exact_mod_cast hBz0
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ (2 * c' * X + 1) ^ (finrank ℚ E * (Fintype.card σ + D).choose D) := by
        refine pow_le_pow_right₀ hone ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hMon_le

/-- **The box count, logarithmic form.** -/
theorem box_log_le (E : Type*) [Field E] [NumberField E] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {σ : Type*} [Fintype σ] (D : ℕ) (X : ℝ), 0 ≤ X →
      ∀ P : Finset (MvPolynomial σ E),
        (∀ f ∈ P, f.totalDegree ≤ D ∧ ∀ m, IsIntegral ℤ (f.coeff m) ∧ house (f.coeff m) ≤ X) →
        Real.log (P.card : ℝ) ≤
          finrank ℚ E * ((Fintype.card σ + D).choose D : ℝ) * Real.log (2 * c * X + 1) := by
  obtain ⟨c, hc0, h⟩ := box_card_le E
  refine ⟨c, hc0, ?_⟩
  intro σ _ D X hX P hP
  have hb := h D X hX P hP
  have hone : (1 : ℝ) ≤ 2 * c * X + 1 := by nlinarith
  have hl : 0 ≤ Real.log (2 * c * X + 1) := Real.log_nonneg hone
  rcases Nat.eq_zero_or_pos P.card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · have hpos : (0 : ℝ) < P.card := by exact_mod_cast h0
    calc Real.log (P.card : ℝ)
        ≤ Real.log ((2 * c * X + 1) ^ (finrank ℚ E * (Fintype.card σ + D).choose D)) :=
          Real.log_le_log hpos hb
      _ = _ := by rw [Real.log_pow]; push_cast; ring

end

end CandidateI.Thin.Arith
