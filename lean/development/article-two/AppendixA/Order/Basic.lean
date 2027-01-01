import AppendixA.Statements
import AppendixA.Order.ImageDegree

/-!
# Run 158 · basic API for the notions of `A152.Statements`

`hilb`, `deg`, `dim` against openai/math (`hilbert`, `IsHilbertPoly`, `projectiveDegree`);
integrality of degrees (`DegreeNatStatement`); sanity values on affine space; the
single-component Bézout bound (mult.tex 84–95, one component) through the vendored
`section_degree`.
-/

noncomputable section

namespace A158

open MvPolynomial Filter A152
open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

universe u v

variable {C : Type u} [Field C] {σ : Type v}

/-- Coordinates of `C[σ]/I`. -/
def coord (I : Ideal (MvPolynomial σ C)) : σ → MvPolynomial σ C ⧸ I :=
  fun i => Ideal.Quotient.mk I (X i)

lemma aeval_coord (I : Ideal (MvPolynomial σ C)) :
    aeval (coord I) = Ideal.Quotient.mkₐ C I := by
  ext i; simp [coord]

lemma aeval_coord_apply (I : Ideal (MvPolynomial σ C)) (Q : MvPolynomial σ C) :
    aeval (coord I) Q = Ideal.Quotient.mk I Q := by
  rw [aeval_coord]; rfl

lemma hilb_eq (I : Ideal (MvPolynomial σ C)) (m : ℕ) : hilb I m = hilbert C (coord I) m := by
  unfold hilb hilbert
  rw [← map_restrict, aeval_coord]

lemma isHilbPoly_iff (I : Ideal (MvPolynomial σ C)) (p : Polynomial ℚ) :
    IsHilbPoly I p ↔ IsHilbertPoly C (coord I) p := by
  simp only [IsHilbPoly, IsHilbertPoly, hilb_eq]

lemma adjoin_coord (I : Ideal (MvPolynomial σ C)) :
    Algebra.adjoin C (Set.range (coord I)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, aeval_coord, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective C I

variable [Finite σ]

lemma exists_isHilbPoly (I : Ideal (MvPolynomial σ C)) : ∃ p, IsHilbPoly I p := by
  obtain ⟨p, hp⟩ := hilbert_exists C (coord I)
  exact ⟨p, (isHilbPoly_iff I p).2 hp⟩

omit [Finite σ] in
lemma IsHilbPoly.unique {I : Ideal (MvPolynomial σ C)} {p q : Polynomial ℚ}
    (hp : IsHilbPoly I p) (hq : IsHilbPoly I q) : p = q :=
  ((isHilbPoly_iff I p).1 hp).unique C ((isHilbPoly_iff I q).1 hq)

omit [Finite σ] in
lemma deg_eq {I : Ideal (MvPolynomial σ C)} {p : Polynomial ℚ} (hp : IsHilbPoly I p) :
    deg I = projectiveDegree p := by
  classical
  unfold deg
  split_ifs with h
  · rw [IsHilbPoly.unique (Classical.choose_spec h) hp]; rfl
  · exact absurd ⟨p, hp⟩ h

/-- Degrees of proper ideals are positive integers. -/
lemma deg_nat {I : Ideal (MvPolynomial σ C)} (hI : I ≠ ⊤) : ∃ k : ℕ, 1 ≤ k ∧ deg I = k := by
  obtain ⟨p, hp⟩ := exists_isHilbPoly I
  have : Nontrivial (MvPolynomial σ C ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨e, he, h⟩ := ((isHilbPoly_iff I p).1 hp).degree_pos
  exact ⟨e, he, (deg_eq hp).trans h⟩

lemma one_le_deg {I : Ideal (MvPolynomial σ C)} (hI : I ≠ ⊤) : 1 ≤ deg I := by
  obtain ⟨k, hk, h⟩ := deg_nat hI
  rw [h]; exact_mod_cast hk

lemma deg_pos {I : Ideal (MvPolynomial σ C)} (hI : I ≠ ⊤) : 0 < deg I :=
  zero_lt_one.trans_le (one_le_deg hI)

theorem degreeNat [Fintype σ] : DegreeNatStatement C σ := fun _ hX => deg_nat hX.ne_top

lemma dim_eq {I : Ideal (MvPolynomial σ C)} (hI : I.IsPrime) {p : Polynomial ℚ}
    (hp : IsHilbPoly I p) : dim I = p.natDegree := by
  have := hI
  exact Vendor.ImageDegree.dim (adjoin_coord I) ((isHilbPoly_iff I p).1 hp)

/-! ## Affine space -/

lemma hilb_bot (m : ℕ) :
    hilb (⊥ : Ideal (MvPolynomial σ C)) m = (m + Nat.card σ).choose (Nat.card σ) := by
  rw [hilb_eq]
  have e : coord (⊥ : Ideal (MvPolynomial σ C)) = ⇑(Ideal.Quotient.mkₐ C ⊥) ∘ X := rfl
  have hinj : Function.Injective (Ideal.Quotient.mkₐ C (⊥ : Ideal (MvPolynomial σ C))) :=
    fun a b h => by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h
      exact h
  rw [e, Vendor.ImageDegree.hilbert_map_of_injective _ hinj]
  exact hilbert_ai C X (algebraicIndependent_X ..) m

lemma isHilbPoly_bot :
    IsHilbPoly (⊥ : Ideal (MvPolynomial σ C)) (Polynomial.preHilbertPoly ℚ (Nat.card σ) 0) :=
  Eventually.of_forall fun m => by
    rw [hilb_bot, Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (Nat.zero_le (m + Nat.card σ)),
      tsub_zero]

lemma deg_bot : deg (⊥ : Ideal (MvPolynomial σ C)) = 1 := by
  rw [deg_eq isHilbPoly_bot, projectiveDegree, Polynomial.leadingCoeff,
    Polynomial.natDegree_preHilbertPoly, Polynomial.coeff_preHilbertPoly_self]
  simp [Nat.factorial_ne_zero]

lemma dim_bot : dim (⊥ : Ideal (MvPolynomial σ C)) = Nat.card σ := by
  rw [dim_eq (inferInstance : (⊥ : Ideal (MvPolynomial σ C)).IsPrime) isHilbPoly_bot,
    Polynomial.natDegree_preHilbertPoly]

/-! ## Quotients of quotients -/

omit [Finite σ] in
/-- The coordinates of `(C[σ]/X)/(X'/X)` are those of `C[σ]/X'`. -/
lemma hilbert_quot {X X' : Ideal (MvPolynomial σ C)} (h : X ≤ X') (m : ℕ) :
    hilbert C (⇑(Ideal.Quotient.mkₐ C (X'.map (Ideal.Quotient.mk X))) ∘ coord X) m = hilb X' m := by
  rw [hilb_eq, ← Vendor.ImageDegree.hilbert_map_of_injective
    (DoubleQuot.quotQuotEquivQuotOfLEₐ C h).toAlgHom (DoubleQuot.quotQuotEquivQuotOfLEₐ C h).injective]
  rfl

omit [Finite σ] in
lemma adjoin_quot {X : Ideal (MvPolynomial σ C)} (P : Ideal (MvPolynomial σ C ⧸ X)) :
    Algebra.adjoin C (Set.range (⇑(Ideal.Quotient.mkₐ C P) ∘ coord X)) = ⊤ := by
  rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_coord, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective C P

omit [Finite σ] in
lemma map_mem_minimalPrimes {X X' : Ideal (MvPolynomial σ C)} {Q : MvPolynomial σ C}
    (hX' : X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes) :
    X'.map (Ideal.Quotient.mk X) ∈ (Ideal.span {Ideal.Quotient.mk X Q}).minimalPrimes := by
  have e := Ideal.minimalPrimes_map_of_surjective (Ideal.Quotient.mk_surjective (I := X))
    (Ideal.span {Q})
  rw [Ideal.map_span, Set.image_singleton, Ideal.mk_ker, sup_comm] at e
  rw [e]
  exact ⟨X', hX', rfl⟩

/-! ## One component of a hypersurface cut (mult.tex 84–95, one component) -/

/-- A component `X'` of `X ∩ {Q = 0}` has dimension `dim X − 1` and degree at most
`e · deg X`, for `X` irreducible, `Q ∉ I(X)`, `deg Q ≤ e`. Any field. -/
theorem section_dim_deg {X : Ideal (MvPolynomial σ C)} (hX : X.IsPrime)
    {Q : MvPolynomial σ C} (hQ : Q ∉ X) {e : ℕ} (he : Q.totalDegree ≤ e)
    {X' : Ideal (MvPolynomial σ C)} (hX' : X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes) :
    dim X' + 1 = dim X ∧ deg X' ≤ e * deg X := by
  have := hX
  have hXX' : X ≤ X' := le_sup_left.trans hX'.1.2
  have hX'p : X'.IsPrime := hX'.1.1
  obtain ⟨p, hp⟩ := exists_isHilbPoly X
  obtain ⟨q, hq⟩ := exists_isHilbPoly X'
  have hq' : IsHilbertPoly C (⇑(Ideal.Quotient.mkₐ C (X'.map (Ideal.Quotient.mk X))) ∘ coord X) q := by
    simpa only [IsHilbertPoly, hilbert_quot hXX', IsHilbPoly] using hq
  have ha : Ideal.Quotient.mk X Q ∈ productsLe C (coord X) e := by
    rw [← aeval_coord_apply]; exact aeval_productsLe he _
  have hne : Ideal.Quotient.mk X Q ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨h1, h2⟩ := Vendor.ImageDegree.section_degree (adjoin_coord X) ((isHilbPoly_iff X p).1 hp)
    ha hne _ (map_mem_minimalPrimes hX') hq' (adjoin_quot _)
  refine ⟨?_, ?_⟩
  · rw [dim_eq hX'p hq, dim_eq hX hp, h1]; push_cast; rfl
  · rw [deg_eq hq, deg_eq hp, mul_comm]; exact h2

/-- The dimension half of `A152.BezoutStatement`. -/
theorem bezout_pure [Fintype σ] {X : Ideal (MvPolynomial σ C)} {Q : MvPolynomial σ C} {e d : ℕ}
    (hX : X.IsPrime) (hd : dim X = d) (hQ : Q ∉ X) (he : Q.totalDegree ≤ e) :
    ∀ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes, dim X' + 1 = d := fun _ hX' =>
  (section_dim_deg hX hQ he hX').1.trans hd

end A158
