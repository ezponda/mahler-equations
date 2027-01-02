import Mathlib

/-!
# Width along a linear weight and exponent differences (Article I, Section 8)

For a weight `ℓ : σ → ℚ`, the largest and the smallest weight on the support of
a nonzero polynomial add under multiplication over a domain (Lemma `width` of
Article I: `w_ℓ(fg) = w_ℓ(f) + w_ℓ(g)`). We prove the two consequences used for
Theorem A(1):

* `const_of_dvd`: a divisor of a polynomial whose support has a single weight has
  a single weight on its support;
* `mem_diffSpace_of_dvd`: if `Q` divides `∏ᵢ Pᵢ` and `Q(0) ≠ 0`, every exponent
  vector of `Q` lies in `L = Σᵢ span_ℚ {a - b : a, b ∈ supp Pᵢ}`
  (Proposition `diffspan` of Article I).

The width is not given its own definition: the statements below use the
maximal and minimal weights directly. The file depends on Mathlib only.
-/

set_option autoImplicit false

namespace CandidateI.Width

open MvPolynomial Finset

section Weight

variable {σ R : Type*} [CommRing R]

/-- The parts of largest weight multiply: some monomial of `f * g` has weight
equal to the sum of the largest weights on the supports of `f` and `g`. -/
theorem exists_top [IsDomain R] (ℓ : σ → ℚ) {f g : MvPolynomial σ R} {a b : σ →₀ ℕ}
    (ha : a ∈ f.support) (hb : b ∈ g.support)
    (amax : ∀ x ∈ f.support, Finsupp.weight ℓ x ≤ Finsupp.weight ℓ a)
    (bmax : ∀ y ∈ g.support, Finsupp.weight ℓ y ≤ Finsupp.weight ℓ b) :
    ∃ c ∈ (f * g).support, Finsupp.weight ℓ c = Finsupp.weight ℓ a + Finsupp.weight ℓ b := by
  classical
  have hF : weightedHomogeneousComponent ℓ (Finsupp.weight ℓ a) f ≠ 0 := by
    intro h
    have e : (weightedHomogeneousComponent ℓ (Finsupp.weight ℓ a) f).coeff a = 0 := by
      rw [h]; simp
    rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at e
    exact (mem_support_iff.mp ha) e
  have hG : weightedHomogeneousComponent ℓ (Finsupp.weight ℓ b) g ≠ 0 := by
    intro h
    have e : (weightedHomogeneousComponent ℓ (Finsupp.weight ℓ b) g).coeff b = 0 := by
      rw [h]; simp
    rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at e
    exact (mem_support_iff.mp hb) e
  obtain ⟨c, hc⟩ := ne_zero_iff.mp (mul_ne_zero hF hG)
  have hom := (weightedHomogeneousComponent_isWeightedHomogeneous (w := ℓ)
    (Finsupp.weight ℓ a) f).mul
    (weightedHomogeneousComponent_isWeightedHomogeneous (w := ℓ) (Finsupp.weight ℓ b) g)
  have wc : Finsupp.weight ℓ c = Finsupp.weight ℓ a + Finsupp.weight ℓ b := hom hc
  refine ⟨c, ?_, wc⟩
  rw [mem_support_iff]
  have same : (f * g).coeff c =
      (weightedHomogeneousComponent ℓ (Finsupp.weight ℓ a) f *
        weightedHomogeneousComponent ℓ (Finsupp.weight ℓ b) g).coeff c := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxy : x.1 + x.2 = c := mem_antidiagonal.mp hx
    have wsum : Finsupp.weight ℓ x.1 + Finsupp.weight ℓ x.2 =
        Finsupp.weight ℓ a + Finsupp.weight ℓ b := by
      rw [← map_add, hxy, wc]
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h1 : f.coeff x.1 = 0
    · simp [h1]
    by_cases h2 : g.coeff x.2 = 0
    · simp [h2]
    have l1 := amax x.1 (mem_support_iff.mpr h1)
    have l2 := bmax x.2 (mem_support_iff.mpr h2)
    have e1 : Finsupp.weight ℓ x.1 = Finsupp.weight ℓ a := by linarith
    have e2 : Finsupp.weight ℓ x.2 = Finsupp.weight ℓ b := by linarith
    rw [ite_eq_left e1, ite_eq_left e2]
  rw [same]
  exact hc

theorem weight_neg (ℓ : σ → ℚ) (x : σ →₀ ℕ) :
    Finsupp.weight (-ℓ) x = -Finsupp.weight ℓ x := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.neg_apply, smul_neg,
    Finset.sum_neg_distrib]

/-- Lemma `width` of Article I, in the form used for Theorem A(1). If the support of
`P ≠ 0` has a single weight, so does the support of every divisor of `P`. -/
theorem const_of_dvd [IsDomain R] (ℓ : σ → ℚ) {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ∣ P)
    (hom : ∀ x ∈ P.support, ∀ y ∈ P.support, Finsupp.weight ℓ x = Finsupp.weight ℓ y) :
    ∀ x ∈ Q.support, ∀ y ∈ Q.support, Finsupp.weight ℓ x = Finsupp.weight ℓ y := by
  obtain ⟨G, rfl⟩ := hQ
  have nQ : Q.support.Nonempty := support_nonempty.mpr (left_ne_zero_of_mul hP)
  have nG : G.support.Nonempty := support_nonempty.mpr (right_ne_zero_of_mul hP)
  obtain ⟨a1, ha1, m1⟩ := Q.support.exists_max_image (Finsupp.weight ℓ) nQ
  obtain ⟨a0, ha0, m0⟩ := Q.support.exists_min_image (Finsupp.weight ℓ) nQ
  obtain ⟨b1, hb1, n1⟩ := G.support.exists_max_image (Finsupp.weight ℓ) nG
  obtain ⟨b0, hb0, n0⟩ := G.support.exists_min_image (Finsupp.weight ℓ) nG
  obtain ⟨c1, hc1, e1⟩ := exists_top ℓ ha1 hb1 m1 n1
  obtain ⟨c0, hc0, e0⟩ := exists_top (-ℓ) ha0 hb0
    (fun x hx => by rw [weight_neg, weight_neg]; linarith [m0 x hx])
    (fun y hy => by rw [weight_neg, weight_neg]; linarith [n0 y hy])
  rw [weight_neg, weight_neg, weight_neg] at e0
  have h10 := hom c1 hc1 c0 hc0
  have q1 := m0 a1 ha1
  have q2 := n0 b1 hb1
  intro x hx y hy
  have := m1 x hx
  have := m0 x hx
  have := m1 y hy
  have := m0 y hy
  linarith

/-- A polynomial whose support has a single weight `m` (Mathlib's
`IsWeightedHomogeneous`) passes the hypothesis of `const_of_dvd`. -/
theorem const_of_homogeneous (ℓ : σ → ℚ) {P : MvPolynomial σ R} {m : ℚ}
    (h : IsWeightedHomogeneous ℓ P m) :
    ∀ x ∈ P.support, ∀ y ∈ P.support, Finsupp.weight ℓ x = Finsupp.weight ℓ y :=
  fun _ hx _ hy => (h (mem_support_iff.mp hx)).trans (h (mem_support_iff.mp hy)).symm

/-- Largest weight on the support of a nonzero polynomial. -/
noncomputable def maxW (ℓ : σ → ℚ) (f : MvPolynomial σ R) (h : f ≠ 0) : ℚ :=
  f.support.sup' (support_nonempty.mpr h) (Finsupp.weight ℓ)

/-- Smallest weight on the support of a nonzero polynomial. -/
noncomputable def minW (ℓ : σ → ℚ) (f : MvPolynomial σ R) (h : f ≠ 0) : ℚ :=
  f.support.inf' (support_nonempty.mpr h) (Finsupp.weight ℓ)

/-- The width `w_ℓ(f) = max_{supp f} ℓ - min_{supp f} ℓ` of Lemma `width`. -/
noncomputable def width (ℓ : σ → ℚ) (f : MvPolynomial σ R) (h : f ≠ 0) : ℚ :=
  maxW ℓ f h - minW ℓ f h

theorem maxW_mul [IsDomain R] (ℓ : σ → ℚ) {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    maxW ℓ (f * g) (mul_ne_zero hf hg) = maxW ℓ f hf + maxW ℓ g hg := by
  classical
  apply le_antisymm
  · unfold maxW
    rw [Finset.sup'_le_iff]
    intro c hc
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul f g hc)
    rw [map_add]
    apply add_le_add
    · rw [Finset.le_sup'_iff]
      exact ⟨x, hx, le_rfl⟩
    · rw [Finset.le_sup'_iff]
      exact ⟨y, hy, le_rfl⟩
  · obtain ⟨a, ha, ea⟩ := Finset.exists_mem_eq_sup' (support_nonempty.mpr hf) (Finsupp.weight ℓ)
    obtain ⟨b, hb, eb⟩ := Finset.exists_mem_eq_sup' (support_nonempty.mpr hg) (Finsupp.weight ℓ)
    have amax : ∀ x ∈ f.support, Finsupp.weight ℓ x ≤ Finsupp.weight ℓ a := by
      intro x hx
      rw [← ea, Finset.le_sup'_iff]
      exact ⟨x, hx, le_rfl⟩
    have bmax : ∀ y ∈ g.support, Finsupp.weight ℓ y ≤ Finsupp.weight ℓ b := by
      intro y hy
      rw [← eb, Finset.le_sup'_iff]
      exact ⟨y, hy, le_rfl⟩
    obtain ⟨c, hc, ec⟩ := exists_top ℓ ha hb amax bmax
    unfold maxW
    rw [ea, eb, ← ec, Finset.le_sup'_iff]
    exact ⟨c, hc, le_rfl⟩

theorem minW_mul [IsDomain R] (ℓ : σ → ℚ) {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    minW ℓ (f * g) (mul_ne_zero hf hg) = minW ℓ f hf + minW ℓ g hg := by
  classical
  apply le_antisymm
  · obtain ⟨a, ha, ea⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hf) (Finsupp.weight ℓ)
    obtain ⟨b, hb, eb⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hg) (Finsupp.weight ℓ)
    have amin : ∀ x ∈ f.support, Finsupp.weight ℓ a ≤ Finsupp.weight ℓ x := by
      intro x hx
      rw [← ea, Finset.inf'_le_iff]
      exact ⟨x, hx, le_rfl⟩
    have bmin : ∀ y ∈ g.support, Finsupp.weight ℓ b ≤ Finsupp.weight ℓ y := by
      intro y hy
      rw [← eb, Finset.inf'_le_iff]
      exact ⟨y, hy, le_rfl⟩
    obtain ⟨c, hc, ec⟩ := exists_top (-ℓ) ha hb
      (fun x hx => by rw [weight_neg, weight_neg]; linarith [amin x hx])
      (fun y hy => by rw [weight_neg, weight_neg]; linarith [bmin y hy])
    rw [weight_neg, weight_neg, weight_neg] at ec
    unfold minW
    rw [ea, eb, Finset.inf'_le_iff]
    exact ⟨c, hc, by linarith⟩
  · unfold minW
    rw [Finset.le_inf'_iff]
    intro c hc
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul f g hc)
    rw [map_add]
    apply add_le_add
    · rw [Finset.inf'_le_iff]
      exact ⟨x, hx, le_rfl⟩
    · rw [Finset.inf'_le_iff]
      exact ⟨y, hy, le_rfl⟩

/-- **Lemma `width` of Article I**, first assertion: `w_ℓ(fg) = w_ℓ(f) + w_ℓ(g)`. -/
theorem width_mul [IsDomain R] (ℓ : σ → ℚ) {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    width ℓ (f * g) (mul_ne_zero hf hg) = width ℓ f hf + width ℓ g hg := by
  unfold width
  rw [maxW_mul ℓ hf hg, minW_mul ℓ hf hg]
  ring

end Weight

section Differences

variable {σ K : Type*} [Field K]

/-- The exponent vector of a monomial, in `ℚ^σ`. -/
def vec (a : σ →₀ ℕ) : σ → ℚ := fun i => (a i : ℚ)

/-- `L(P) = span_ℚ {a - b : a, b ∈ supp P}`. -/
def diffSpan (P : MvPolynomial σ K) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ {v | ∃ x ∈ P.support, ∃ y ∈ P.support, v = vec x - vec y}

/-- `L = Σᵢ L(Pᵢ)`, the exponent-difference space of a finite list of operators. -/
def diffSpace {I : Type*} (P : I → MvPolynomial σ K) : Submodule ℚ (σ → ℚ) :=
  ⨆ i, diffSpan (P i)

/-- The exponent vector as a combination of the coordinate vectors. -/
theorem vec_eq_sum [Fintype σ] [DecidableEq σ] (a : σ →₀ ℕ) :
    vec a = ∑ i, (a i : ℚ) • Pi.single i (1 : ℚ) := by
  ext j
  simp [vec, Finset.sum_apply, Pi.single_apply]

/-- A linear form on `ℚ^σ`, read on exponent vectors, is a weight. -/
theorem dual_vec [Fintype σ] [DecidableEq σ] (φ : Module.Dual ℚ (σ → ℚ)) (a : σ →₀ ℕ) :
    φ (vec a) = Finsupp.weight (fun i => φ (Pi.single i 1)) a := by
  rw [vec_eq_sum, map_sum, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)]
  simp only [map_smul, smul_eq_mul, nsmul_eq_mul]

/-- Proposition `diffspan` of Article I. Let `Q` divide `∏ᵢ Pᵢ` with every `Pᵢ ≠ 0`
and `Q(0) ≠ 0`. Then every exponent vector of `Q` lies in `L = Σᵢ L(Pᵢ)`. -/
theorem mem_diffSpace_of_dvd [Fintype σ] {I : Type*} [Fintype I]
    (P : I → MvPolynomial σ K) (hP : ∀ i, P i ≠ 0) {Q : MvPolynomial σ K}
    (hQ : Q ∣ ∏ i, P i) (h0 : constantCoeff Q ≠ 0) {b : σ →₀ ℕ} (hb : b ∈ Q.support) :
    vec b ∈ diffSpace P := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  let ℓ : σ → ℚ := fun i => φ (Pi.single i 1)
  -- every `Pᵢ` has a single `ℓ`-weight on its support
  have homP (i : I) : ∃ m : ℚ, IsWeightedHomogeneous ℓ (P i) m := by
    obtain ⟨a, ha⟩ := support_nonempty.mpr (hP i)
    refine ⟨Finsupp.weight ℓ a, ?_⟩
    intro x hx
    have hmem : vec x - vec a ∈ diffSpace P :=
      Submodule.mem_iSup_of_mem i (Submodule.subset_span
        (show vec x - vec a ∈ {v | ∃ x ∈ (P i).support, ∃ y ∈ (P i).support, v = vec x - vec y}
          from ⟨x, mem_support_iff.mpr hx, a, ha, rfl⟩))
    have z := hφ _ hmem
    rw [map_sub, dual_vec, dual_vec, sub_eq_zero] at z
    exact z
  choose m hm using homP
  have prodHom : IsWeightedHomogeneous ℓ (∏ i, P i) (∑ i, m i) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => hm i
  have prod0 : (∏ i, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP i
  have hQconst := const_of_dvd ℓ prod0 hQ (const_of_homogeneous ℓ prodHom)
  have z0 : (0 : σ →₀ ℕ) ∈ Q.support := by
    rw [mem_support_iff, ← constantCoeff_eq]
    exact h0
  have wb := hQconst b hb 0 z0
  rw [map_zero] at wb
  rw [dual_vec]
  exact wb

/-- The span of the exponent vectors of the supports of a family of divisors. -/
theorem span_le_diffSpace [Fintype σ] {I J : Type*} [Fintype I]
    (P : I → MvPolynomial σ K) (hP : ∀ i, P i ≠ 0) (Q : J → MvPolynomial σ K)
    (hQ : ∀ j, Q j ∣ ∏ i, P i) (h0 : ∀ j, constantCoeff (Q j) ≠ 0) :
    Submodule.span ℚ (⋃ j, vec '' ((Q j).support : Set (σ →₀ ℕ))) ≤ diffSpace P := by
  rw [Submodule.span_le]
  intro v hv
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  obtain ⟨b, hb, rfl⟩ := hj
  exact mem_diffSpace_of_dvd P hP (hQ j) (h0 j) hb

/-- Over `ℚ^σ` the difference space has dimension at most `|σ|`. -/
theorem finrank_diffSpace_le_card [Fintype σ] {I : Type*} (P : I → MvPolynomial σ K) :
    Module.finrank ℚ (diffSpace P) ≤ Fintype.card σ :=
  (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℚ).le

/-- **Lemma `width` of Article I**, second assertion: if `D` divides `P ≠ 0` and
`D(0) ≠ 0`, then `supp D ⊂ L(P)`. -/
theorem mem_diffSpan_of_dvd [Fintype σ] {P D : MvPolynomial σ K} (hP : P ≠ 0) (hD : D ∣ P)
    (h0 : constantCoeff D ≠ 0) {b : σ →₀ ℕ} (hb : b ∈ D.support) : vec b ∈ diffSpan P := by
  have h := mem_diffSpace_of_dvd (fun _ : Unit => P) (fun _ => hP) (by simpa using hD) h0 hb
  simpa [diffSpace] using h

theorem vec_zero : vec (0 : σ →₀ ℕ) = 0 := by
  ext
  simp [vec]

/-- With `P(0) ≠ 0`, `L(P) = span_ℚ (supp P)`. -/
theorem diffSpan_eq_span {P : MvPolynomial σ K} (h0 : constantCoeff P ≠ 0) :
    diffSpan P = Submodule.span ℚ (vec '' (P.support : Set (σ →₀ ℕ))) := by
  have z0 : (0 : σ →₀ ℕ) ∈ P.support := by
    rw [mem_support_iff, ← constantCoeff_eq]
    exact h0
  apply le_antisymm
  · rw [diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      (Submodule.subset_span ⟨y, hy, rfl⟩)
  · rw [Submodule.span_le]
    rintro v ⟨x, hx, rfl⟩
    have e : vec x = vec x - vec 0 := by rw [vec_zero, sub_zero]
    rw [SetLike.mem_coe, e]
    exact Submodule.subset_span
      (show vec x - vec 0 ∈ {v | ∃ x ∈ P.support, ∃ y ∈ P.support, v = vec x - vec y}
        from ⟨x, hx, 0, z0, rfl⟩)

/-- Remark `fourconditions`, (b) ⇒ (c): the difference space lies in the span
of all the supports. -/
theorem diffSpace_le_span {I : Type*} (P : I → MvPolynomial σ K) :
    diffSpace P ≤ Submodule.span ℚ (⋃ i, vec '' ((P i).support : Set (σ →₀ ℕ))) := by
  refine iSup_le fun i => ?_
  rw [diffSpan, Submodule.span_le]
  rintro v ⟨x, hx, y, hy, rfl⟩
  exact Submodule.sub_mem _
    (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩))
    (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩))

/-- A difference space bounded by a subspace containing every exponent. -/
theorem diffSpan_le {P : MvPolynomial σ K} {W : Submodule ℚ (σ → ℚ)}
    (h : ∀ a ∈ P.support, vec a ∈ W) : diffSpan P ≤ W := by
  rw [diffSpan, Submodule.span_le]
  rintro v ⟨x, hx, y, hy, rfl⟩
  exact W.sub_mem (h x hx) (h y hy)

/-- **Proposition `twoforms`, (i) ⇔ (ii)**, for any `Δ` with `Δ(0) ≠ 0` that is a
multiple of every `D_j` and divides `∏ D_j` (the normalized least common
multiple of the reduced denominators has both properties):
`span supp Δ = Σ_j span supp D_j`. -/
theorem span_support_eq_iSup [Fintype σ] {J : Type*} [Fintype J] (D : J → MvPolynomial σ K)
    {Δ : MvPolynomial σ K} (hD0 : ∀ j, constantCoeff (D j) ≠ 0) (hΔ0 : constantCoeff Δ ≠ 0)
    (dvd : ∀ j, D j ∣ Δ) (dvdp : Δ ∣ ∏ j, D j) :
    Submodule.span ℚ (vec '' (Δ.support : Set (σ →₀ ℕ))) =
      ⨆ j, Submodule.span ℚ (vec '' ((D j).support : Set (σ →₀ ℕ))) := by
  have ne (Q : MvPolynomial σ K) (h : constantCoeff Q ≠ 0) : Q ≠ 0 := by
    rintro rfl
    exact h (map_zero _)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨b, hb, rfl⟩
    have h := mem_diffSpace_of_dvd D (fun j => ne _ (hD0 j)) dvdp hΔ0 hb
    have e : diffSpace D = ⨆ j, Submodule.span ℚ (vec '' ((D j).support : Set (σ →₀ ℕ))) :=
      iSup_congr fun j => diffSpan_eq_span (hD0 j)
    rw [e] at h
    exact h
  · refine iSup_le fun j => ?_
    rw [Submodule.span_le]
    rintro v ⟨b, hb, rfl⟩
    have h := mem_diffSpan_of_dvd (ne _ hΔ0) (dvd j) (hD0 j) hb
    rw [diffSpan_eq_span hΔ0] at h
    exact h

end Differences

section Rename

variable {σ τ K : Type*} [Field K]

/-- Exponent vectors along an injective change of variables: extension by zero. -/
theorem vec_mapDomain {ι : σ → τ} (hι : Function.Injective ι) (a : σ →₀ ℕ) :
    vec (Finsupp.mapDomain ι a) = Function.ExtendByZero.linearMap ℚ ι (vec a) := by
  ext t
  rw [Function.ExtendByZero.linearMap_apply]
  by_cases h : ∃ s, ι s = t
  · obtain ⟨s, rfl⟩ := h
    simp only [vec, Finsupp.mapDomain_apply_of_injective hι, hι.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    simp only [vec, Pi.zero_apply, Nat.cast_eq_zero]
    exact Finsupp.mapDomain_of_notMem_range a t (by rintro ⟨s, hs⟩; exact h ⟨s, hs⟩)

/-- Renaming along an injective map does not raise the dimension of the
difference space. -/
theorem finrank_diffSpace_rename [Fintype σ] [Fintype τ] {I : Type*} {ι : σ → τ} (hι : Function.Injective ι)
    (P : I → MvPolynomial σ K) :
    Module.finrank ℚ (diffSpace fun i => rename ι (P i)) ≤ Module.finrank ℚ (diffSpace P) := by
  classical
  have le : diffSpace (fun i => rename ι (P i)) ≤
      (diffSpace P).map (Function.ExtendByZero.linearMap ℚ ι) := by
    show (⨆ i, diffSpan (rename ι (P i))) ≤ _
    refine iSup_le fun i => ?_
    rw [diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    rw [support_rename_of_injective hι, Finset.mem_image] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    rw [vec_mapDomain hι, vec_mapDomain hι, ← map_sub]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_iSup_of_mem i (Submodule.subset_span
        (show vec x - vec y ∈ {v | ∃ x ∈ (P i).support, ∃ y ∈ (P i).support, v = vec x - vec y}
          from ⟨x, hx, y, hy, rfl⟩)))
  exact (Submodule.finrank_mono le).trans
    (Submodule.finrank_map_le (Function.ExtendByZero.linearMap ℚ ι) _)

end Rename

end CandidateI.Width
