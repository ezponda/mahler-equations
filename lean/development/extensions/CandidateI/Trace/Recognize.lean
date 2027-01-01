import CandidateI.Trace.Components
import CandidateI.Trace.Rays

/-!
# Proposition 9.3 (`thintest`): recognizing a finite trace

Article I, `thin.tex`, Proposition `thintest`, with the proof of Section 9.10. Let `Q`, `Q(0) = 1`, be
a common denominator of the entries of a list, `p ∈ S` and `D = Q|_{X_p = 0}`.
* `recognize`: (a), (b) and (c) of the proposition.
* `denominator_ray`: if the directions of the exponents of `G` tend to one point `x`, and `V G = U` is
  reduced, then all exponents of a factor of `V` lie on the ray of `x`; this uses the
  minimum-weight argument and the equality case of the Cauchy-Schwarz inequality, as printed.
* `point_vector`: assertion (c) for one point of the trace.
* `exponents_of_finite`: (i) ⇒ (iii).
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.TraceTest
open scoped Classical

namespace CandidateI.Trace.Recognize
noncomputable section

open CandidateI.Trace.Directions CandidateI.Trace.Pieces CandidateI.Trace.Components
open CandidateI.Trace.MinimumWeight CandidateI.Trace.Rays

local instance : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ

variable {S : Alphabet}

/-! ### Linear forms on directions -/

/-- The linear weight `a ↦ ∑_ℓ w_ℓ a_ℓ log ℓ`. -/
def weight (w : S → ℝ) : (S →₀ ℕ) →+ ℝ where
  toFun a := ∑ ℓ, w ℓ * ((a ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ))
  map_zero' := by simp
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finsupp.add_apply, Nat.cast_add]
    ring

theorem weight_apply (w : S → ℝ) (a : S →₀ ℕ) :
    weight w a = ∑ ℓ, w ℓ * ((a ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ)) := rfl

theorem weight_eq (hs : PrimeSet S) (w : S → ℝ) {a : S →₀ ℕ} (ha : 0 < Lg a) :
    weight w a = Lg a * ∑ ℓ, w ℓ * dir a ℓ := by
  rw [weight_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [dir_apply hs]
  field_simp

/-- If every linear form that is positive at `x`, `∑ x_ℓ = 1`, is positive at the exponent `e ≠ 0`,
then `x` is the direction of `e` (equality in the Cauchy-Schwarz inequality). -/
theorem dir_eq_of_positive (hs : PrimeSet S) {e : S →₀ ℕ} (he : e ≠ 0) {x : S → ℝ}
    (hx : ∑ ℓ, x ℓ = 1) (h : ∀ w : S → ℝ, 0 < ∑ ℓ, w ℓ * x ℓ → 0 < weight w e) : dir e = x := by
  set z : S → ℝ := fun ℓ => (e ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) with hz
  set n2 := ∑ ℓ, z ℓ * z ℓ with hn2
  set ip := ∑ ℓ, z ℓ * x ℓ with hip
  have hL := Lg_pos hs he
  have hLz : Lg e = ∑ ℓ, z ℓ := rfl
  -- the form `⟨·, x⟩ |z|² − ⟨·, z⟩ ⟨z, x⟩`
  let w : S → ℝ := fun ℓ => n2 * x ℓ - ip * z ℓ
  have w0 : weight w e = 0 := by
    calc weight w e = ∑ ℓ, (n2 * (z ℓ * x ℓ) - ip * (z ℓ * z ℓ)) :=
          Finset.sum_congr rfl fun ℓ _ => by simp only [w, hz]; ring
      _ = n2 * ip - ip * n2 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := by ring
  have w1 : ∑ ℓ, w ℓ * x ℓ ≤ 0 := by
    by_contra hcon
    have := h w (not_le.mp hcon)
    rw [w0] at this
    exact lt_irrefl _ this
  have w2 : ∑ ℓ, w ℓ * w ℓ = n2 * ∑ ℓ, w ℓ * x ℓ := by
    have e1 : ∑ ℓ, w ℓ * w ℓ = n2 * ∑ ℓ, w ℓ * x ℓ - ip * weight w e := by
      rw [weight_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [w, hz]
      ring
    rw [e1, w0, mul_zero, sub_zero]
  have hn0 : 0 ≤ n2 := Finset.sum_nonneg fun ℓ _ => mul_self_nonneg _
  have w3 : ∑ ℓ, w ℓ * w ℓ ≤ 0 := by
    rw [w2]
    exact mul_nonpos_of_nonneg_of_nonpos hn0 w1
  have w4 : ∀ ℓ, w ℓ = 0 := fun ℓ => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ => mul_self_nonneg (w ℓ))).mp
      (le_antisymm w3 (Finset.sum_nonneg fun ℓ _ => mul_self_nonneg _)) ℓ (mem_univ ℓ)
    exact mul_self_eq_zero.mp this
  have w5 : ∀ ℓ, n2 * x ℓ = ip * z ℓ := fun ℓ => by
    have := w4 ℓ
    simp only [w] at this
    linarith
  have w6 : n2 = ip * Lg e := by
    have : ∑ ℓ, n2 * x ℓ = ∑ ℓ, ip * z ℓ := Finset.sum_congr rfl fun ℓ _ => w5 ℓ
    rwa [← Finset.mul_sum, ← Finset.mul_sum, hx, mul_one, ← hLz] at this
  have hn2pos : 0 < n2 := by
    obtain ⟨ℓ, hℓ⟩ := Finsupp.ne_iff.mp he
    have h1 : e ℓ ≠ 0 := by simpa using hℓ
    have h2 : 0 < z ℓ := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h1)
      (Fam.prime_pos (fun ℓ h => hs ℓ h) ℓ)
    exact (mul_pos h2 h2).trans_le (Finset.single_le_sum (f := fun ℓ => z ℓ * z ℓ)
      (fun ℓ _ => mul_self_nonneg _) (mem_univ ℓ))
  have hip0 : ip ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at w6
    exact hn2pos.ne' w6
  funext ℓ
  rw [dir_apply hs, div_eq_iff hL.ne']
  have h1 := w5 ℓ
  rw [w6] at h1
  have h2 : ip * (Lg e * x ℓ) = ip * z ℓ := by linarith
  have h3 := mul_left_cancel₀ hip0 h2
  change z ℓ = x ℓ * Lg e
  linarith

/-! ### The ray of a denominator -/

/-- **The denominator of a series with one limit direction.** Let the exponents of `G` have constant
`p`-entry `k`, and let their directions `dir a'` tend to `x`, `∑ x_ℓ = 1`. If `V G = U` is reduced,
then every exponent `e ≠ 0` of every divisor of `V` has the direction `x`. -/
theorem denominator_ray (hs : PrimeSet S) {pS : S} {G : RowRing S} {k : ℕ} {x : S → ℝ}
    (hx : ∑ ℓ, x ℓ = 1) (hk : ∀ a, MvPowerSeries.coeff a G ≠ 0 → a pS = k)
    (lim : ∀ ε > 0, ∃ M : ℝ, ∀ a, MvPowerSeries.coeff a G ≠ 0 → M < Lg (a.erase pS) →
      dist (dir (a.erase pS)) x < ε)
    {U V : MvPolynomial S K} (rel : IsRelPrime U V) (eq : (V : RowRing S) * G = U)
    {P : MvPolynomial S K} (hP : P ∣ V) {e : S →₀ ℕ} (he : P.coeff e ≠ 0) (he0 : e ≠ 0) :
    dir e = x := by
  refine dir_eq_of_positive hs he0 hx fun w hw => ?_
  -- the support of `G` is finite below every bound for the weight `w`
  have fin : FiniteBelow (weight w) G := by
    intro c
    set s := ∑ ℓ, w ℓ * x ℓ
    set W := ∑ ℓ, |w ℓ|
    have hW : 0 ≤ W := Finset.sum_nonneg fun ℓ _ => abs_nonneg _
    obtain ⟨M, hM⟩ := lim (s / (2 * (W + 1))) (by positivity)
    set c' := c - w pS * ((k : ℝ) * Real.log ((pS : ℕ) : ℝ))
    refine (finite_bounded hs pS k (max (max M 0) (c' * (2 / s)))).subset ?_
    rintro a ⟨ha, hac⟩
    refine ⟨hk a ha, ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have h0 : 0 < Lg (a.erase pS) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hcon
    have h1 := hM a ha (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hcon)
    have h2 : c' * (2 / s) < Lg (a.erase pS) := lt_of_le_of_lt (le_max_right _ _) hcon
    -- the value of the form at the direction
    have h3 : s / 2 ≤ ∑ ℓ, w ℓ * dir (a.erase pS) ℓ := by
      have e1 : |∑ ℓ, w ℓ * dir (a.erase pS) ℓ - s| ≤ W * (s / (2 * (W + 1))) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist _ _ ℓ).trans h1.le
      have e2 : W * (s / (2 * (W + 1))) ≤ s / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have e3 := (abs_le.mp (e1.trans e2)).1
      linarith
    have h4 : weight w a = w pS * ((k : ℝ) * Real.log ((pS : ℕ) : ℝ)) +
        weight w (a.erase pS) := by
      conv_lhs => rw [← Finsupp.single_add_erase pS a, map_add, hk a ha]
      congr 1
      rw [weight_apply, Finset.sum_eq_single pS]
      · rw [Finsupp.single_eq_same]
      · intro ℓ _ hℓ
        rw [Finsupp.single_eq_of_ne hℓ, Nat.cast_zero, zero_mul, mul_zero]
      · intro h
        exact absurd (mem_univ _) h
    rw [weight_eq hs w h0] at h4
    have h5 : Lg (a.erase pS) * (s / 2) ≤ c' := by
      have := mul_le_mul_of_nonneg_left h3 h0.le
      simp only [c']
      linarith
    have h6 : c' * (2 / s) * (s / 2) = c' := by field_simp
    have h7 := mul_lt_mul_of_pos_right h2 (half_pos hw)
    rw [h6] at h7
    linarith
  -- the minimum-weight argument for the divisor `P`
  obtain ⟨V', rfl⟩ := hP
  have eq' : (P : RowRing S) * ((V' : RowRing S) * G + ((0 : MvPolynomial S K) : RowRing S)) = U := by
    rw [MvPolynomial.coe_zero, add_zero, ← mul_assoc, ← MvPolynomial.coe_mul]
    exact eq
  have rel' : IsRelPrime U P := fun q h1 h2 => rel h1 (h2.mul_right _)
  exact (minimum_weight eq' rel' (weight w) (fin.combination V' 0)).2 e he he0

/-- Exponents of the same direction are multiples of one primitive vector. -/
theorem multiple_of_dir (hs : PrimeSet S) {v e : S →₀ ℕ} (hv : Primitive v) (he : e ≠ 0)
    (h : dir e = dir v) : ∃ n : ℕ, e = n • v := by
  obtain ⟨l, hl⟩ := hv.exists_ne
  refine multiple_of_primitive hv hl fun ℓ => ?_
  have hLv := Lg_pos hs hv.ne_zero
  have hLe := Lg_pos hs he
  have log0 : ∀ ℓ : S, Real.log ((ℓ : ℕ) : ℝ) ≠ 0 := fun ℓ =>
    (Fam.prime_pos (fun ℓ h => hs ℓ h) ℓ).ne'
  have key : ∀ ℓ : S, (e ℓ : ℝ) * Lg v = v ℓ * Lg e := by
    intro ℓ
    have h1 := congrFun h ℓ
    rw [dir_apply hs, dir_apply hs, div_eq_div_iff hLe.ne' hLv.ne'] at h1
    refine mul_right_cancel₀ (log0 ℓ) ?_
    linarith
  have h1 := key ℓ
  have h2 := key l
  have h3 : Lg v * ((v l : ℝ) * e ℓ) = Lg v * (e l * v ℓ) := by
    calc Lg v * ((v l : ℝ) * e ℓ) = v l * (e ℓ * Lg v) := by ring
      _ = (v l * Lg e) * v ℓ := by rw [h1]; ring
      _ = (e l * Lg v) * v ℓ := by rw [h2]
      _ = _ := by ring
  exact_mod_cast mul_left_cancel₀ hLv.ne' h3

/-- A polynomial whose exponents are multiples of `v` is `g(X^v)`. -/
theorem exists_univariate {P : MvPolynomial S K} {v : S →₀ ℕ}
    (h : ∀ e, P.coeff e ≠ 0 → ∃ n : ℕ, e = n • v) :
    ∃ g : Polynomial K, Polynomial.aeval (monomial v (1 : K)) g = P := by
  choose! n hn using h
  refine ⟨∑ e ∈ P.support, Polynomial.monomial (n e) (P.coeff e), ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Polynomial.aeval_monomial, MvPolynomial.monomial_pow, one_pow, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul_monomial, mul_one, ← hn e (MvPolynomial.mem_support_iff.mp he)]

/-- A nonconstant `g(X^v)` with nonzero constant term is divisible by some `1 − λ X^v`, `λ ≠ 0`. -/
theorem exists_binomial {P : MvPolynomial S K} (hP : ¬ IsUnit P) (hP0 : P.coeff 0 ≠ 0) {v : S →₀ ℕ}
    (hv : v ≠ 0) (h : ∀ e, P.coeff e ≠ 0 → ∃ n : ℕ, e = n • v) :
    ∃ lam : K, lam ≠ 0 ∧ 1 - C lam * monomial v (1 : K) ∣ P := by
  obtain ⟨g, rfl⟩ := exists_univariate h
  have hg : g.degree ≠ 0 := by
    intro hdeg
    apply hP
    rw [Polynomial.eq_C_of_degree_eq_zero hdeg, Polynomial.aeval_C]
    refine IsUnit.map _ (isUnit_iff_ne_zero.mpr fun h0 => ?_)
    rw [Polynomial.eq_C_of_degree_eq_zero hdeg, h0, map_zero, Polynomial.degree_zero] at hdeg
    exact absurd hdeg (by simp)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root g hg
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply hP0
    rw [← constantCoeff_eq]
    have e1 : constantCoeff (Polynomial.aeval (monomial v (1 : K)) g) = g.eval 0 := by
      have h1 : constantCoeff (monomial v (1 : K)) = 0 := by
        rw [constantCoeff_monomial, ite_eq_right hv]
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, h1, Polynomial.eval, MvPolynomial.algebraMap_eq,
        constantCoeff_comp_C]
    rw [e1]
    exact hμ
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
  refine ⟨μ⁻¹, inv_ne_zero hμ0, ?_⟩
  have e2 : Polynomial.aeval (monomial v (1 : K)) g =
      (monomial v (1 : K) - C μ) * Polynomial.aeval (monomial v (1 : K)) q := by
    conv_lhs => rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rfl
  rw [e2]
  refine Dvd.dvd.mul_right ⟨-C μ, ?_⟩ _
  have e3 : (C μ⁻¹ * C μ : MvPolynomial S K) = 1 := by rw [← C_mul, inv_mul_cancel₀ hμ0, C_1]
  linear_combination -(monomial v (1 : K)) * e3

/-! ### A finite trace -/

variable {L : Labels} {I : Type} [Fintype I]

omit [Fintype I] in
theorem trace_sum (hs : PrimeSet S) (A : I → L → RowRing S) (p : ℕ) {x : S → ℝ}
    (hx : x ∈ trace A p) : ∑ ℓ, x ℓ = 1 := by
  have h := hx.1
  rw [limitingSupport_eq] at h
  exact (Fam.limSupport_sub S hs (listSupport_smooth hs A) h).2

section Point

variable {A : I → L → RowRing S} {pS : S} {δ R : ℝ}

omit [Fintype I] in
/-- The directions of a piece at an isolated point of the trace tend to that point. -/
theorem piece_limit (hs : PrimeSet S) (hδ : 0 < δ) {x : S → ℝ} (sep : Separated A pS {x} δ)
    (i : I) (j : L) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ a, MvPowerSeries.coeff a (piece A pS {x} δ R i j k) ≠ 0 → M < Lg (a.erase pS) →
      dist (dir (a.erase pS)) x < ε := by
  have hm : 0 < min ε δ := lt_min hε hδ
  obtain ⟨A₁, -, near⟩ := near_trace hs A pS
    (Metric.isOpen_thickening (δ := min ε δ) (E := trace A pS)) (Metric.self_subset_thickening hm _)
  refine ⟨A₁ * (1 + k), fun a ha hbig => ?_⟩
  obtain ⟨⟨hak, -, hdir⟩, hB⟩ := coeff_part_ne.mp ha
  obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.mp (near i j a hB (by rw [hak]; exact hbig))
  obtain ⟨x', hx', hdx⟩ := Metric.mem_thickening_iff.mp hdir
  rw [Set.mem_singleton_iff] at hx'
  subst hx'
  have hzx : z = x' := by
    by_contra hne
    have h1 := sep.2 x' rfl z hz hne
    have h2 := dist_triangle_left x' z (dir (a.erase pS))
    have h3 := min_le_right ε δ
    linarith
  subst hzx
  exact hdz.trans_le (min_le_left _ _)

/-- **Assertion (c) for one point.** An isolated point `x` of the trace is `x(s(v))` for a primitive
`v` with `v_p = 0`, and `1 − λ X^v` divides `D` for some `λ ≠ 0`. -/
theorem point_vector (hs : PrimeSet S) (d : Denominator A) (hδ : 0 < δ) {x : S → ℝ}
    (hx : x ∈ trace A pS) (sep : Separated A pS {x} δ) (hR : Large d pS δ R) :
    ∃ v : S →₀ ℕ, Primitive v ∧ v pS = 0 ∧ x = dir v ∧
      ∃ lam : K, lam ≠ 0 ∧ 1 - C lam * monomial v (1 : K) ∣ d.D pS := by
  obtain ⟨i, j, k, U, V, rel, dvd, eq, nu⟩ := piece_nonunit hs d hδ sep hR ⟨x, rfl⟩
  have hV0 : V ≠ 0 := fun h => by
    rw [h, zero_dvd_iff] at dvd
    exact pow_ne_zero _ (d.D_ne_zero pS) dvd
  obtain ⟨ϖ, irr, hϖ⟩ := WfDvdMonoid.exists_irreducible_factor nu hV0
  have hϖD : ϖ ∣ d.D pS := dvd_of_dvd_pow irr hϖ dvd
  have ray : ∀ e, ϖ.coeff e ≠ 0 → e ≠ 0 → dir e = x := fun e he he0 =>
    denominator_ray hs (trace_sum hs A pS hx) (fun a ha => (coeff_part_ne.mp ha).1.1)
      (piece_limit hs hδ sep i j k) rel eq hϖ he he0
  have h00 : ϖ.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := hϖD
    have h1 := d.coeff_D_zero pS
    rw [hq, ← constantCoeff_eq, map_mul, constantCoeff_eq, h0, zero_mul] at h1
    exact zero_ne_one h1
  -- a nonzero exponent
  obtain ⟨e₀, he₀, hne₀⟩ : ∃ e, ϖ.coeff e ≠ 0 ∧ e ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    apply irr.not_isUnit
    have h1 : ϖ = C (ϖ.coeff 0) := by
      refine MvPolynomial.ext _ _ fun e => ?_
      rw [MvPolynomial.coeff_C]
      split_ifs with h2
      · rw [h2]
      · by_contra h3
        exact h2 (h e h3).symm
    rw [h1]
    exact (isUnit_iff_ne_zero.mpr h00).map C
  obtain ⟨v, n, prim, hn, rfl⟩ := exists_primitive hne₀
  have hv : dir v = x := by
    rw [← ray _ he₀ hne₀]
    exact (xvec_smul hs v hn).symm
  have hvp : v pS = 0 := by
    have h1 := congrFun hv pS
    rw [hx.2 pS.2, dir_apply hs, div_eq_zero_iff, or_iff_left (Lg_pos hs prim.ne_zero).ne',
      mul_eq_zero, or_iff_left (Fam.prime_pos (fun ℓ h => hs ℓ h) pS).ne', Nat.cast_eq_zero] at h1
    exact h1
  obtain ⟨lam, hlam, hdvd⟩ := exists_binomial irr.not_isUnit h00 prim.ne_zero fun e he => by
    by_cases he0 : e = 0
    · exact ⟨0, by rw [he0, zero_smul]⟩
    · exact multiple_of_dir hs prim he0 ((ray e he he0).trans hv.symm)
  exact ⟨v, prim, hvp, hv.symm, lam, hlam, hdvd.trans hϖD⟩

/-- **(iii) for one piece**: the exponents of a piece at the point `dir v` satisfy
`log s(a') ≤ r (1 + a_p)` or `a' = m v + w` with `log s(w) ≤ r (1 + a_p)`. -/
theorem piece_exponents (hs : PrimeSet S) (d : Denominator A) (hδ : 0 < δ) {v : S →₀ ℕ}
    (prim : Primitive v) (hvp : v pS = 0) (hx : dir v ∈ trace A pS)
    (sep : Separated A pS {dir v} δ) (hR : Large d pS δ R) (i : I) (j : L) (k : ℕ) {a : S →₀ ℕ}
    (ha : MvPowerSeries.coeff a (piece A pS {dir v} δ R i j k) ≠ 0) :
    Lg (a.erase pS) ≤ (R + d.bound) * (1 + k) ∨
      ∃ (m : ℕ) (w : S →₀ ℕ), a.erase pS = m • v + w ∧ Lg w ≤ (R + d.bound) * (1 + k) := by
  obtain ⟨U, V, rel, dvd, eq, bU, hunit⟩ := piece_fraction hs d hδ sep hR i j k
  by_cases hV : IsUnit V
  · exact Or.inl (hunit hV a ha)
  right
  have h00 : V.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := dvd
    have h1 := d.coeff_pow_zero pS (k + 1)
    rw [hq, ← constantCoeff_eq, map_mul, constantCoeff_eq, h0, zero_mul] at h1
    exact zero_ne_one h1
  -- normalize the constant term of `V`
  set c := V.coeff 0
  have one : constantCoeff (C c⁻¹ * V) = 1 := by
    rw [map_mul, constantCoeff_C, constantCoeff_eq]
    exact inv_mul_cancel₀ h00
  have eq' : ((C c⁻¹ * V : MvPolynomial S K) : RowRing S) * piece A pS {dir v} δ R i j k =
      ((C c⁻¹ * U : MvPolynomial S K) : RowRing S) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, mul_assoc, eq]
  obtain ⟨u, hu, coef, hsum⟩ := support_of_denominator one eq' a ha
  have mult : ∀ e ∈ (C c⁻¹ * V).support.erase 0, ∃ n : ℕ, e = n • v := by
    intro e he
    obtain ⟨he0, he1⟩ := Finset.mem_erase.mp he
    rw [MvPolynomial.mem_support_iff, coeff_C_mul] at he1
    refine multiple_of_dir hs prim he0 ?_
    exact denominator_ray hs (trace_sum hs A pS hx) (fun a ha => (coeff_part_ne.mp ha).1.1)
      (piece_limit hs hδ sep i j k) rel eq dvd_rfl (right_ne_zero_of_mul he1) he0
  choose! n hn using mult
  have hsum' : ∑ e ∈ (C c⁻¹ * V).support.erase 0, coef e • e =
      (∑ e ∈ (C c⁻¹ * V).support.erase 0, coef e * n e) • v := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [mul_smul, ← hn e he]
  rw [hsum'] at hsum
  refine ⟨∑ e ∈ (C c⁻¹ * V).support.erase 0, coef e * n e, u.erase pS, ?_, ?_⟩
  · rw [hsum, Finsupp.erase_add, add_comm]
    congr 1
    exact erase_self (by rw [Finsupp.smul_apply, hvp, smul_zero])
  · refine bU u ?_
    rw [MvPolynomial.mem_support_iff, coeff_C_mul] at hu
    exact right_ne_zero_of_mul hu

end Point

/-- Condition (iii) of Proposition 9.3: there are `h ≥ 0` nonzero vectors `v_1, …, v_h ∈ ℕ^S` with
vanishing `p`-entry, and `C ≥ 1`, such that every supported exponent satisfies `|a'| ≤ C (1 + a_p)` or
`a' = m v_k + w` for some `k`, `m ∈ ℕ` and `w ∈ ℕ^S` with `|w| ≤ C (1 + a_p)`. Here `|b|` is the sum
of the entries (`TraceTest.size`). -/
def ExponentCondition (A : I → L → RowRing S) (pS : S) : Prop :=
  ∃ (h : ℕ) (v : Fin h → S →₀ ℕ) (C : ℝ), (∀ k, v k ≠ 0) ∧ (∀ k, v k pS = 0) ∧ 1 ≤ C ∧
    ∀ (i : I) (j : L) (a : S →₀ ℕ), MvPowerSeries.coeff a (A i j) ≠ 0 →
      (size (a.erase pS) : ℝ) ≤ C * (1 + a pS) ∨
      ∃ (k : Fin h) (m : ℕ) (w : S →₀ ℕ), a.erase pS = m • v k + w ∧ (size w : ℝ) ≤ C * (1 + a pS)

theorem size_le_Lg (hs : PrimeSet S) (b : S →₀ ℕ) : (size b : ℝ) * Real.log 2 ≤ Lg b := by
  unfold size Lg
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Real.log_le_log (by norm_num) (by exact_mod_cast (hs ℓ ℓ.2).two_le)

/-- For a finite trace: the vectors of all its points, with (iii) and (c). -/
theorem exponents_of_finite (hs : PrimeSet S) {A : I → L → RowRing S} (d : Denominator A) (pS : S)
    (fin : (trace A pS).Finite) :
    ExponentCondition A pS ∧ ∀ x ∈ trace A pS, ∃ v : S →₀ ℕ, Primitive v ∧ v pS = 0 ∧ x = dir v ∧
      ∃ lam : K, lam ≠ 0 ∧ 1 - C lam * monomial v (1 : K) ∣ d.D pS := by
  have hfin : Finite (trace A pS) := fin
  let f := Finite.equivFin (trace A pS)
  obtain ⟨δ, hδ, hsep⟩ := exists_separation hs A pS f (continuous_of_discreteTopology)
  obtain ⟨R, hR⟩ := exists_large hs d pS hδ
  have sep : ∀ x ∈ trace A pS, Separated A pS {x} δ := by
    intro x hx
    refine ⟨Set.singleton_subset_iff.mpr hx, ?_⟩
    rintro x' rfl y hy hne
    exact hsep ⟨x', hx⟩ ⟨y, hy⟩ fun h => hne (congrArg Subtype.val (f.injective h)).symm
  have vec := fun x hx => point_vector hs d hδ hx (sep x hx) hR
  refine ⟨?_, vec⟩
  choose v prim hvp hv _ using vec
  let v' : Fin (Nat.card (trace A pS)) → S →₀ ℕ := fun k => v (f.symm k).1 (f.symm k).2
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set r := R + d.bound with hr
  have r0 : 0 < r := add_pos_of_pos_of_nonneg hR.pos d.bound_nonneg
  have toSize : ∀ (b : S →₀ ℕ) (k : ℕ), Lg b ≤ r * (1 + k) →
      (size b : ℝ) ≤ max 1 (r / Real.log 2) * (1 + k) := by
    intro b k h
    have h1 := (size_le_Lg hs b).trans h
    rw [← le_div_iff₀ l2] at h1
    calc (size b : ℝ) ≤ r * (1 + k) / Real.log 2 := h1
      _ = r / Real.log 2 * (1 + k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨_, v', max 1 (r / Real.log 2), fun k => (prim _ _).ne_zero, fun k => hvp _ _,
    le_max_left _ _, fun i j a ha => ?_⟩
  by_cases hbig : R * (1 + a pS) < Lg (a.erase pS)
  · -- the exponent belongs to the piece of one point
    obtain ⟨x, hx, hdx⟩ := Metric.mem_thickening_iff.mp (hR.near i j a ha hbig)
    have hxv := hv x hx
    have hx' : dir (v x hx) ∈ trace A pS := hxv ▸ hx
    have hpiece : MvPowerSeries.coeff a (piece A pS {dir (v x hx)} δ R i j (a pS)) ≠ 0 :=
      coeff_part_ne.mpr ⟨⟨rfl, hbig, Metric.mem_thickening_iff.mpr ⟨x, hxv, hdx⟩⟩, ha⟩
    rcases piece_exponents hs d hδ (prim x hx) (hvp x hx) hx' (sep _ hx') hR i j (a pS) hpiece with
      h | ⟨m, w, h1, h2⟩
    · exact Or.inl (toSize _ _ h)
    · refine Or.inr ⟨f ⟨x, hx⟩, m, w, ?_, toSize _ _ h2⟩
      simp only [v', Equiv.symm_apply_apply]
      exact h1
  · refine Or.inl (toSize _ _ ((not_lt.mp hbig).trans ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d.bound_nonneg) (by positivity)

/-- **Proposition 9.3** (label `thintest`, "Recognizing a finite trace"). Let `Q`, `Q(0) = 1`, be a
common denominator of the entries of a finite list, `p ∈ S`, and `D` the restriction of `Q` to
`X_p = 0`.
* (a) The trace at `p` has at most as many connected components as `D` has distinct irreducible
  factors (normalized by `ϖ(0) = 1`).
* (b) Equivalent: (i) the trace at `p` is finite; (ii) it is totally disconnected; (iii)
  `ExponentCondition`.
* (c) If the trace at `p` is finite, each of its points is `x(s(v))` for a primitive `v` with
  `v_p = 0` such that `1 − λ X^v` divides `D` for some `λ ≠ 0`.
Uses: none.
Difference: stronger. `Q` is any common denominator with `Q(0) = 1`; the printed `Q` is the least one.
-/
theorem recognize (hs : PrimeSet S) (A : I → L → RowRing S) (Q : MvPolynomial S K)
    (one : constantCoeff Q = 1) (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N)
    {p : ℕ} (hp : p ∈ S) :
    (Finite (ConnectedComponents (trace A p)) ∧
      Nat.card (ConnectedComponents (trace A p)) ≤ (factorSet (restrictP ⟨p, hp⟩ Q)).ncard) ∧
    [(trace A p).Finite, IsTotallyDisconnected (trace A p), ExponentCondition A ⟨p, hp⟩].TFAE ∧
    ((trace A p).Finite → ∀ x ∈ trace A p, ∃ v : S →₀ ℕ, Primitive v ∧ v ⟨p, hp⟩ = 0 ∧
      x = Fam.xvec S (index S v) ∧
      ∃ lam : K, lam ≠ 0 ∧ 1 - C lam * monomial v (1 : K) ∣ restrictP ⟨p, hp⟩ Q) := by
  have reg : ∀ i j, RegularOperator S (A i j) := fun i j => by
    obtain ⟨N, hN⟩ := num i j
    exact ⟨N, Q, one, hN⟩
  refine ⟨components_le hs A Q one num hp, ?_, fun fin => ?_⟩
  · tfae_have 1 → 2 := trace_totallyDisconnected A p
    tfae_have 2 → 1 := finite_of_totallyDisconnected hs A Q one num hp
    tfae_have 1 → 3 := fun fin => by
      choose N eq using num
      exact (exponents_of_finite hs ⟨Q, N, one, eq⟩ ⟨p, hp⟩ fin).1
    tfae_have 3 → 1 := fun ⟨h, v, C, hv0, hvp, hC, cond⟩ =>
      (trace_finite_fin hs A reg hp v hv0 hvp hC cond).2
    tfae_finish
  · choose N eq using num
    intro x hx
    obtain ⟨v, prim, hvp, hxv, lam, hlam, hdvd⟩ :=
      (exponents_of_finite hs ⟨Q, N, one, eq⟩ ⟨p, hp⟩ fin).2 x hx
    exact ⟨v, prim, hvp, hxv.trans (dir_eq_index v), lam, hlam, hdvd⟩

end
end CandidateI.Trace.Recognize
