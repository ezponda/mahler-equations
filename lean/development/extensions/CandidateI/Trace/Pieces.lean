import CandidateI.Trace.Directions
import CandidateI.Trace.MinimumWeight

/-!
# Splitting by pieces of the trace (Article I, Section 9.10)

Let `Q`, `Q(0) = 1`, be a common denominator of the entries of a list, `D = Q|_{X_p = 0}`, and let
`Z` be a part of the trace at `p` at distance at least `4δ` from the rest. For an entry `B` and
`k ≥ 0` let `G` be the part of `B` at the exponents `a` with `a_p = k`, `log s(a') > R (1 + k)` and
`dir a'` within `δ` of `Z` (`piece`). For `R` large:
* `piece_product`: `D^{k+1} G` is a polynomial, and its exponents satisfy
  `log s(a') ≤ (R + C')(1 + k)`;
* `piece_fraction`: hence `G = U/V` in lowest terms, with `V ∣ D^{k+1}` and the same bound for the
  exponents of `U`; if `V` is a unit, the exponents of `G` satisfy it too;
* `piece_nonunit`: if `Z` is not empty, then `V` is not a unit for some entry and some `k`;
* `no_common_factor`: the denominators `V` of two different pieces have no common irreducible factor.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.TraceTest
open scoped Classical

namespace CandidateI.Trace.Pieces
noncomputable section

open CandidateI.Trace.Directions CandidateI.Trace.MinimumWeight

variable {S : Alphabet}

/-! ### Parts of a series -/

/-- The part of the series `B` at the exponents in `E`. -/
def part (B : RowRing S) (E : Set (S →₀ ℕ)) : RowRing S :=
  fun a => if a ∈ E then MvPowerSeries.coeff a B else 0

theorem coeff_part (B : RowRing S) (E : Set (S →₀ ℕ)) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (part B E) = if a ∈ E then MvPowerSeries.coeff a B else 0 := rfl

theorem coeff_part_ne {B : RowRing S} {E : Set (S →₀ ℕ)} {a : S →₀ ℕ} :
    MvPowerSeries.coeff a (part B E) ≠ 0 ↔ a ∈ E ∧ MvPowerSeries.coeff a B ≠ 0 := by
  rw [coeff_part]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- A series with finite support is a polynomial. -/
theorem exists_polynomial {G : RowRing S} (h : {a | MvPowerSeries.coeff a G ≠ 0}.Finite) :
    ∃ P : MvPolynomial S K, (P : RowRing S) = G := by
  refine ⟨∑ a ∈ h.toFinset, monomial a (MvPowerSeries.coeff a G), ?_⟩
  refine MvPowerSeries.ext fun b => ?_
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · by_contra hne
    exact hb (h.mem_toFinset.mpr (Ne.symm hne))

/-! ### The weight `log s(a')` -/

/-- The additive map `a ↦ −log s(a')`. -/
def negErase (pS : S) : (S →₀ ℕ) →+ ℝ where
  toFun a := -Lg (a.erase pS)
  map_zero' := by rw [Finsupp.erase_zero, Lg_zero, neg_zero]
  map_add' a b := by rw [Finsupp.erase_add, Lg_add, neg_add]

/-- Bounds for a product with a polynomial of nonzero constant term pass to the other factor. -/
theorem bound_of_product (pS : S) {c : MvPolynomial S K} (hc : c.coeff 0 ≠ 0) {G : RowRing S}
    (fin : {a | MvPowerSeries.coeff a G ≠ 0}.Finite) {r : ℝ}
    (h : ∀ b, MvPowerSeries.coeff b ((c : RowRing S) * G) ≠ 0 → Lg (b.erase pS) ≤ r) :
    ∀ a, MvPowerSeries.coeff a G ≠ 0 → Lg (a.erase pS) ≤ r := by
  intro a ha
  have hG : G ≠ 0 := by
    rintro rfl
    exact ha (map_zero _)
  obtain ⟨e, he, least⟩ := Finset.exists_min_image c.support (negErase pS)
    ⟨0, MvPolynomial.mem_support_iff.mpr hc⟩
  obtain ⟨b, hb, -, hw⟩ := lowest_product (negErase pS) hG
    (fun x => fin.subset fun a h => h.1) (MvPolynomial.mem_support_iff.mp he)
    (fun q hq => least q (MvPolynomial.mem_support_iff.mpr hq)) pS
  have h1 := hw a ha
  have h2 := least 0 (MvPolynomial.mem_support_iff.mpr hc)
  have h3 := h b hb
  rw [map_zero] at h2
  change -Lg (b.erase pS) ≤ negErase pS e + -Lg (a.erase pS) at h1
  linarith

/-! ### The data -/

variable {L : Labels} {I : Type}

/-- A common denominator `Q`, `Q(0) = 1`, of the entries of a list, with the numerators. -/
structure Denominator (A : I → L → RowRing S) where
  /-- The denominator. -/
  Q : MvPolynomial S K
  /-- The numerators. -/
  N : I → L → MvPolynomial S K
  one : constantCoeff Q = 1
  eq : ∀ i j, (Q : RowRing S) * A i j = N i j

variable [Fintype I] {A : I → L → RowRing S}

namespace Denominator

/-- The restriction `D` of `Q` to `X_p = 0`. -/
def D (d : Denominator A) (pS : S) : MvPolynomial S K := restrictP pS d.Q

/-- A common bound for the degrees. -/
def deg (d : Denominator A) : ℕ := d.Q.totalDegree + ∑ x : I × L, (d.N x.1 x.2).totalDegree

/-- The constant `C'` of the bounds for `log s(a')`. -/
def bound (d : Denominator A) : ℝ := d.deg * Lsum S

theorem bound_nonneg (d : Denominator A) : 0 ≤ d.bound :=
  mul_nonneg (Nat.cast_nonneg _) Lsum_nonneg

omit [Fintype I] in
theorem coeff_D_zero (d : Denominator A) (pS : S) : (d.D pS).coeff 0 = 1 := by
  rw [D, coeff_restrictP, ite_eq_left Finsupp.zero_apply, ← constantCoeff_eq, d.one]

omit [Fintype I] in
theorem D_ne_zero (d : Denominator A) (pS : S) : d.D pS ≠ 0 := by
  intro h
  have := d.coeff_D_zero pS
  rw [h, ← constantCoeff_eq, map_zero] at this
  exact zero_ne_one this

omit [Fintype I] in
theorem coeff_pow_zero (d : Denominator A) (pS : S) (n : ℕ) : ((d.D pS) ^ n).coeff 0 = 1 := by
  rw [← constantCoeff_eq, map_pow, constantCoeff_eq, coeff_D_zero, one_pow]

/-- The exponents of `D^{k+1}` have no `X_p` and are bounded in terms of `k`. -/
theorem pow_exponent (d : Denominator A) (pS : S) (k : ℕ) {x : S →₀ ℕ}
    (h : MvPowerSeries.coeff x ((((d.D pS) ^ (k + 1) : MvPolynomial S K)) : RowRing S) ≠ 0) :
    x pS = 0 ∧ Lg x ≤ d.bound * (1 + k) := by
  rw [MvPolynomial.coe_pow] at h
  obtain ⟨h0, h1⟩ := pow_restrict pS d.Q (k + 1) x h
  refine ⟨h0, (Lg_le x).trans ?_⟩
  have h2 : size x ≤ (k + 1) * d.deg := h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have h3 : (size x : ℝ) ≤ (k + 1) * d.deg := by exact_mod_cast h2
  calc (size x : ℝ) * Lsum S ≤ (k + 1) * d.deg * Lsum S :=
        mul_le_mul_of_nonneg_right h3 Lsum_nonneg
    _ = d.bound * (1 + k) := by rw [bound]; ring

/-- The expansion of `B/D^{k+1}`: the exponents `b` of `D^{b_p+1} B` satisfy
`log s(b') ≤ C' (1 + b_p)`. -/
theorem entry_exponent (d : Denominator A) (pS : S) (i : I) (j : L) {b : S →₀ ℕ}
    (h : MvPowerSeries.coeff b
      ((((d.D pS) ^ (b pS + 1) : MvPolynomial S K) : RowRing S) * A i j) ≠ 0) :
    Lg (b.erase pS) ≤ d.bound * (1 + b pS) := by
  rw [MvPolynomial.coe_pow] at h
  have h1 := expansion pS (d.eq i j) b h
  have h2 : max (d.N i j).totalDegree d.Q.totalDegree ≤ d.deg := by
    refine max_le ?_ (Nat.le_add_right _ _)
    exact (Finset.single_le_sum (f := fun x : I × L => (d.N x.1 x.2).totalDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ (i, j))).trans (Nat.le_add_left _ _)
  have h3 : (size (b.erase pS) : ℝ) ≤ d.deg * (b pS + 1) := by
    exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
  refine (Lg_le _).trans ?_
  calc (size (b.erase pS) : ℝ) * Lsum S ≤ d.deg * (b pS + 1) * Lsum S :=
        mul_le_mul_of_nonneg_right h3 Lsum_nonneg
    _ = d.bound * (1 + b pS) := by rw [bound]; ring

end Denominator

/-! ### Pieces -/

/-- The exponents with `a_p = k`, `log s(a') > R (1 + k)` and direction within `δ` of `Z`. -/
def region (pS : S) (Z : Set (S → ℝ)) (δ R : ℝ) (k : ℕ) : Set (S →₀ ℕ) :=
  {a | a pS = k ∧ R * (1 + k) < Lg (a.erase pS) ∧ dir (a.erase pS) ∈ Metric.thickening δ Z}

/-- The part `G_{k,Z}` of an entry. -/
def piece (A : I → L → RowRing S) (pS : S) (Z : Set (S → ℝ)) (δ R : ℝ) (i : I) (j : L) (k : ℕ) :
    RowRing S := part (A i j) (region pS Z δ R k)

/-- `R` is large enough for the thickness `δ`: products with `D^{k+1}` move directions by less than
`δ`, and all supported exponents with `log s(a') > R (1 + a_p)` are within `δ` of the trace. -/
structure Large (d : Denominator A) (pS : S) (δ R : ℝ) : Prop where
  pos : 0 < R
  drift : d.bound ≤ δ * R
  near : ∀ i j a, MvPowerSeries.coeff a (A i j) ≠ 0 → R * (1 + a pS) < Lg (a.erase pS) →
    dir (a.erase pS) ∈ Metric.thickening δ (trace A pS)

theorem exists_large (hs : PrimeSet S) (d : Denominator A) (pS : S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, Large d pS δ R := by
  obtain ⟨A₁, h1, near⟩ := near_trace hs A pS (Metric.isOpen_thickening (δ := δ) (E := trace A pS))
    (Metric.self_subset_thickening hδ _)
  refine ⟨max A₁ (d.bound / δ), lt_max_of_lt_left h1, ?_, fun i j a ha hlt => near i j a ha ?_⟩
  · have := le_max_right A₁ (d.bound / δ)
    rw [div_le_iff₀ hδ] at this
    linarith
  · refine lt_of_le_of_lt ?_ hlt
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- `Z` is a part of the trace at distance at least `4δ` from the rest. -/
def Separated (A : I → L → RowRing S) (pS : S) (Z : Set (S → ℝ)) (δ : ℝ) : Prop :=
  Z ⊆ trace A pS ∧ ∀ x ∈ Z, ∀ y ∈ trace A pS, y ∉ Z → 4 * δ ≤ dist x y

variable {pS : S} {Z : Set (S → ℝ)} {δ R : ℝ}

/-- **`D^{k+1} G` is a polynomial of bounded degree**: no cancellation between different pieces. -/
theorem piece_product (hs : PrimeSet S) (d : Denominator A) (hδ : 0 < δ) (sep : Separated A pS Z δ)
    (hR : Large d pS δ R) (i : I) (j : L) (k : ℕ) {b : S →₀ ℕ}
    (hb : MvPowerSeries.coeff b ((((d.D pS) ^ (k + 1) : MvPolynomial S K) : RowRing S) *
      piece A pS Z δ R i j k) ≠ 0) :
    b pS = k ∧ Lg (b.erase pS) ≤ (R + d.bound) * (1 + k) := by
  have k0 : (0 : ℝ) < 1 + k := by positivity
  have R0 := hR.pos
  -- the effect of an exponent of `D^{k+1}`
  have drift : ∀ x y : S →₀ ℕ, x + y = b →
      MvPowerSeries.coeff x (((d.D pS) ^ (k + 1) : MvPolynomial S K) : RowRing S) ≠ 0 →
      y pS = b pS ∧ Lg (b.erase pS) ≤ Lg (y.erase pS) + d.bound * (1 + k) ∧
        (R * (1 + k) < Lg (y.erase pS) → dist (dir (b.erase pS)) (dir (y.erase pS)) < δ) := by
    intro x y hxy hx
    obtain ⟨hx0, hx1⟩ := d.pow_exponent pS k hx
    have e : b.erase pS = x + y.erase pS := by rw [← hxy, Finsupp.erase_add, erase_self hx0]
    refine ⟨by rw [← hxy, Finsupp.add_apply, hx0, zero_add], by rw [e, Lg_add]; linarith,
      fun hy => ?_⟩
    have hy0 : 0 < Lg (y.erase pS) := lt_trans (by positivity) hy
    rw [e]
    refine (dist_dir_add hs x hy0).trans_lt ?_
    rw [div_lt_iff₀ hy0]
    calc Lg x ≤ d.bound * (1 + k) := hx1
      _ ≤ δ * R * (1 + k) := mul_le_mul_of_nonneg_right hR.drift k0.le
      _ = δ * (R * (1 + k)) := by ring
      _ < δ * Lg (y.erase pS) := mul_lt_mul_of_pos_left hy hδ
  obtain ⟨x, y, hxy, hx, hy⟩ := supp_mul hb
  obtain ⟨⟨hyk, hyR, hyZ⟩, -⟩ := coeff_part_ne.mp hy
  obtain ⟨h1, h2, h3⟩ := drift x y hxy hx
  have hbk : b pS = k := h1.symm.trans hyk
  refine ⟨hbk, ?_⟩
  by_contra hlarge
  rw [not_le] at hlarge
  -- the direction of `b` is close to `Z`
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hyZ
  have hbz : dist (dir (b.erase pS)) z < 2 * δ := by
    have := dist_triangle (dir (b.erase pS)) (dir (y.erase pS)) z
    have := h3 hyR
    linarith
  -- so the coefficient of the product is that of `D^{k+1} B`
  have same : MvPowerSeries.coeff b ((((d.D pS) ^ (k + 1) : MvPolynomial S K) : RowRing S) *
      piece A pS Z δ R i j k) =
      MvPowerSeries.coeff b ((((d.D pS) ^ (k + 1) : MvPolynomial S K) : RowRing S) * A i j) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨x', y'⟩ hxy' => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy'
    change x' + y' = b at hxy'
    by_cases hx' : MvPowerSeries.coeff x' (((d.D pS) ^ (k + 1) : MvPolynomial S K) : RowRing S) = 0
    · rw [hx', zero_mul, zero_mul]
    congr 1
    change MvPowerSeries.coeff y' (part (A i j) (region pS Z δ R k)) = MvPowerSeries.coeff y' (A i j)
    rw [coeff_part]
    split_ifs with hreg
    · rfl
    by_contra hne
    apply hreg
    obtain ⟨h1', h2', h3'⟩ := drift x' y' hxy' hx'
    have hyk' : y' pS = k := h1'.trans hbk
    have hbig : R * (1 + k) < Lg (y'.erase pS) := by nlinarith
    refine ⟨hyk', hbig, ?_⟩
    have hnear := hR.near i j y' (Ne.symm hne) (by rw [hyk']; exact hbig)
    obtain ⟨z', hz', hyz'⟩ := Metric.mem_thickening_iff.mp hnear
    refine Metric.mem_thickening_iff.mpr ⟨z', ?_, hyz'⟩
    by_contra hz''
    have h4 := sep.2 z hz z' hz' hz''
    have h5 := h3' hbig
    have h6 := dist_triangle z (dir (b.erase pS)) z'
    have h7 := dist_triangle (dir (b.erase pS)) (dir (y'.erase pS)) z'
    have h8 := dist_comm z (dir (b.erase pS))
    linarith
  rw [same, ← hbk] at hb
  have h4 := d.entry_exponent pS i j hb
  rw [hbk] at h4
  nlinarith

/-- **The reduced fraction of a piece.** `G = U/V` in lowest terms, with `V ∣ D^{k+1}`; the exponents
of `U` satisfy `log s(a') ≤ (R + C')(1 + k)`, and so do those of `G` if `V` is a unit. -/
theorem piece_fraction (hs : PrimeSet S) (d : Denominator A) (hδ : 0 < δ)
    (sep : Separated A pS Z δ) (hR : Large d pS δ R) (i : I) (j : L) (k : ℕ) :
    ∃ U V : MvPolynomial S K, IsRelPrime U V ∧ V ∣ (d.D pS) ^ (k + 1) ∧
      (V : RowRing S) * piece A pS Z δ R i j k = U ∧
      (∀ a, U.coeff a ≠ 0 → Lg (a.erase pS) ≤ (R + d.bound) * (1 + k)) ∧
      (IsUnit V → ∀ a, MvPowerSeries.coeff a (piece A pS Z δ R i j k) ≠ 0 →
        Lg (a.erase pS) ≤ (R + d.bound) * (1 + k)) := by
  set G := piece A pS Z δ R i j k
  set E : MvPolynomial S K := (d.D pS) ^ (k + 1)
  have prod := fun b => piece_product hs d hδ sep hR i j k (b := b)
  have fin : {b | MvPowerSeries.coeff b ((E : RowRing S) * G) ≠ 0}.Finite :=
    (finite_bounded hs pS k ((R + d.bound) * (1 + k))).subset fun b hb => prod b hb
  obtain ⟨W, hW⟩ := exists_polynomial fin
  have hE : E ≠ 0 := pow_ne_zero _ (d.D_ne_zero pS)
  obtain ⟨V, U, c, rel, hcV, hcU⟩ := UniqueFactorizationMonoid.exists_reduced_factors E hE W
  have hc : c ≠ 0 := by
    rintro rfl
    exact hE (by rw [← hcV, zero_mul])
  have hc0 : c.coeff 0 ≠ 0 := by
    intro h
    have h1 := d.coeff_pow_zero pS (k + 1)
    change E.coeff 0 = 1 at h1
    rw [← hcV, ← constantCoeff_eq, map_mul, constantCoeff_eq, h, zero_mul] at h1
    exact zero_ne_one h1
  have hVG : (V : RowRing S) * G = U := by
    have h1 : (c : RowRing S) * ((V : RowRing S) * G) = (c : RowRing S) * U := by
      rw [← mul_assoc, ← MvPolynomial.coe_mul, ← MvPolynomial.coe_mul, hcV, hcU, hW]
    refine mul_left_cancel₀ ?_ h1
    intro h
    exact hc (MvPolynomial.coe_injective _ _ (by rw [h, MvPolynomial.coe_zero]))
  have bU : ∀ a, U.coeff a ≠ 0 → Lg (a.erase pS) ≤ (R + d.bound) * (1 + k) := by
    have h1 := bound_of_product pS hc0 (G := (U : RowRing S))
      (U.support.finite_toSet.subset fun a ha => by
        rw [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at ha
        exact MvPolynomial.mem_support_iff.mpr ha)
      (r := (R + d.bound) * (1 + k)) fun b hb => by
        rw [← MvPolynomial.coe_mul, hcU, hW] at hb
        exact (prod b hb).2
    intro a ha
    exact h1 a (by rwa [MvPolynomial.coeff_coe])
  refine ⟨U, V, rel.symm, ⟨c, by rw [← hcV, mul_comm]⟩, hVG, bU, fun hV a ha => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hV)
  refine bU a ?_
  rw [← MvPolynomial.coeff_coe, ← hVG, MvPolynomial.coe_C, MvPowerSeries.coeff_C_mul]
  exact mul_ne_zero hv.ne_zero ha

/-- **Each piece carries a denominator**: if `Z` is not empty, the denominator of some `G` is not a
unit. -/
theorem piece_nonunit (hs : PrimeSet S) (d : Denominator A) (hδ : 0 < δ)
    (sep : Separated A pS Z δ) (hR : Large d pS δ R) (ne : Z.Nonempty) :
    ∃ (i : I) (j : L) (k : ℕ) (U V : MvPolynomial S K), IsRelPrime U V ∧
      V ∣ (d.D pS) ^ (k + 1) ∧ (V : RowRing S) * piece A pS Z δ R i j k = U ∧ ¬ IsUnit V := by
  obtain ⟨z, hz⟩ := ne
  obtain ⟨i, j, a, ha, hbig, hdist⟩ := trace_approx hs A pS (sep.1 hz) hδ (R + d.bound)
  obtain ⟨U, V, rel, dvd, eq, -, hunit⟩ := piece_fraction hs d hδ sep hR i j (a pS)
  refine ⟨i, j, a pS, U, V, rel, dvd, eq, fun hV => ?_⟩
  refine absurd (hunit hV a (coeff_part_ne.mpr ⟨⟨rfl, ?_, ?_⟩, ha⟩)) (not_le.mpr hbig)
  · refine lt_of_le_of_lt ?_ hbig
    have h1 := d.bound_nonneg
    have h2 : (0 : ℝ) ≤ 1 + a pS := by positivity
    nlinarith
  · exact Metric.mem_thickening_iff.mpr ⟨z, hz, hdist⟩

/-- An irreducible divisor of a power of `D` divides `D`. -/
theorem dvd_of_dvd_pow {ϖ V D : MvPolynomial S K} (irr : Irreducible ϖ) (h : ϖ ∣ V) {n : ℕ}
    (hV : V ∣ D ^ n) : ϖ ∣ D :=
  irr.prime.dvd_of_dvd_pow (h.trans hV)

/-- **Denominators of different pieces have no common factor.** Let `G₁`, `G₂` be series with
constant `p`-entries of their exponents and with directions within `δ` of two sets at distance
at least `4δ`, and let `V_i G_i = U_i` be reduced. Then no irreducible polynomial divides both
`V₁` and `V₂`. -/
theorem no_common_factor (hs : PrimeSet S) (hδ : 0 < δ) {Z₁ Z₂ : Set (S → ℝ)}
    (sep : ∀ x ∈ Z₁, ∀ y ∈ Z₂, 4 * δ ≤ dist x y) {G₁ G₂ : RowRing S} {k₁ k₂ : ℕ}
    (h₁ : ∀ a, MvPowerSeries.coeff a G₁ ≠ 0 →
      a pS = k₁ ∧ dir (a.erase pS) ∈ Metric.thickening δ Z₁)
    (h₂ : ∀ a, MvPowerSeries.coeff a G₂ ≠ 0 →
      a pS = k₂ ∧ dir (a.erase pS) ∈ Metric.thickening δ Z₂)
    {U₁ V₁ U₂ V₂ : MvPolynomial S K} (rel₁ : IsRelPrime U₁ V₁) (rel₂ : IsRelPrime U₂ V₂)
    (eq₁ : (V₁ : RowRing S) * G₁ = U₁) (eq₂ : (V₂ : RowRing S) * G₂ = U₂)
    {ϖ : MvPolynomial S K} (irr : Irreducible ϖ) (d₁ : ϖ ∣ V₁) (d₂ : ϖ ∣ V₂) : False := by
  obtain ⟨V₁', rfl⟩ := d₁
  obtain ⟨V₂', rfl⟩ := d₂
  -- a polynomial multiple of `G` has directions close to those of `G`
  have close : ∀ {Z : Set (S → ℝ)} {G : RowRing S} {k : ℕ} (P : MvPolynomial S K),
      (∀ a, MvPowerSeries.coeff a G ≠ 0 → a pS = k ∧ dir (a.erase pS) ∈ Metric.thickening δ Z) →
      ∃ r : ℝ, ∀ b, MvPowerSeries.coeff b ((P : RowRing S) * G) ≠ 0 → r < Lg b →
        ∃ z ∈ Z, dist (dir b) z < 2 * δ := by
    intro Z G k P hG
    set M : ℝ := P.totalDegree * Lsum S + k * Real.log ((pS : ℕ) : ℝ) with hM
    have hM0 : 0 ≤ M := add_nonneg (mul_nonneg (Nat.cast_nonneg _) Lsum_nonneg)
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg' pS))
    refine ⟨M + M / δ, fun b hb hlt => ?_⟩
    obtain ⟨x, y, hxy, hx, hy⟩ := supp_mul hb
    obtain ⟨hyk, hyZ⟩ := hG y hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hyZ
    have hx1 : Lg x ≤ P.totalDegree * Lsum S := by
      rw [MvPolynomial.coeff_coe] at hx
      exact (Lg_le x).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast size_le_totalDegree hx) Lsum_nonneg)
    have hb' : b = (x + Finsupp.single pS k) + y.erase pS := by
      rw [← hxy, add_assoc, ← hyk, Finsupp.single_add_erase]
    have hx2 : Lg (x + Finsupp.single pS k) ≤ M := by
      rw [Lg_add, Lg_single]
      linarith
    have hy1 : M / δ < Lg (y.erase pS) := by
      rw [hb', Lg_add] at hlt
      linarith
    have hy0 : 0 < Lg (y.erase pS) := lt_of_le_of_lt (by positivity) hy1
    refine ⟨z, hz, ?_⟩
    have h1 : dist (dir b) (dir (y.erase pS)) < δ := by
      rw [hb']
      refine (dist_dir_add hs _ hy0).trans_lt ?_
      rw [div_lt_iff₀ hy0]
      rw [div_lt_iff₀ hδ] at hy1
      linarith
    have := dist_triangle (dir b) (dir (y.erase pS)) z
    linarith
  have hϖ : (ϖ : RowRing S) ≠ 0 := fun h =>
    irr.ne_zero (MvPolynomial.coe_injective _ _ (by rw [h, MvPolynomial.coe_zero]))
  rw [MvPolynomial.coe_mul] at eq₁ eq₂
  -- the common multiple `U₁ U₂/ϖ`
  have common : ((V₁' * U₂ : MvPolynomial S K) : RowRing S) * G₁ =
      ((V₂' * U₁ : MvPolynomial S K) : RowRing S) * G₂ := by
    refine mul_left_cancel₀ hϖ ?_
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul]
    calc (ϖ : RowRing S) * ((V₁' : RowRing S) * U₂ * G₁)
        = ((ϖ : RowRing S) * V₁' * G₁) * U₂ := by ring
      _ = ((ϖ : RowRing S) * V₂' * G₂) * U₁ := by rw [eq₁, eq₂, mul_comm]
      _ = _ := by ring
  have product : (ϖ : RowRing S) * (((V₁' * U₂ : MvPolynomial S K) : RowRing S) * G₁) =
      ((U₁ * U₂ : MvPolynomial S K) : RowRing S) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eq₁]
    ring
  -- it is not a polynomial
  have inf : ¬ {b | MvPowerSeries.coeff b
      (((V₁' * U₂ : MvPolynomial S K) : RowRing S) * G₁) ≠ 0}.Finite := by
    intro fin
    obtain ⟨P, hP⟩ := exists_polynomial fin
    rw [← hP, ← MvPolynomial.coe_mul] at product
    have h : ϖ ∣ U₁ * U₂ := ⟨P, (MvPolynomial.coe_injective _ _ product).symm⟩
    rcases irr.prime.dvd_or_dvd h with h | h
    · exact irr.not_isUnit (rel₁ h (dvd_mul_right _ _))
    · exact irr.not_isUnit (rel₂ h (dvd_mul_right _ _))
  obtain ⟨r₁, c₁⟩ := close (V₁' * U₂) h₁
  obtain ⟨r₂, c₂⟩ := close (V₂' * U₁) h₂
  -- so it has an exponent with a direction close to both sets
  obtain ⟨b, hb, hbig⟩ : ∃ b, MvPowerSeries.coeff b
      (((V₁' * U₂ : MvPolynomial S K) : RowRing S) * G₁) ≠ 0 ∧ max r₁ r₂ < Lg b := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    refine inf (((Set.finite_Iic (⌊max r₁ r₂ / Real.log 2⌋₊)).biUnion fun k _ =>
      finite_bounded hs pS k (max r₁ r₂)).subset fun b hb => ?_)
    have h1 := h b hb
    have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : Real.log 2 ≤ Real.log ((pS : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (hs pS pS.2).two_le)
    refine Set.mem_iUnion₂.mpr ⟨b pS, Nat.le_floor ?_, rfl, ?_⟩
    · rw [le_div_iff₀ l2]
      exact ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (term_le_Lg b pS)).trans h1
    · have h3 := Lg_split pS b
      have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (b pS)) (log_nonneg' pS)
      linarith
  obtain ⟨z₁, hz₁, e₁⟩ := c₁ b hb ((le_max_left _ _).trans_lt hbig)
  obtain ⟨z₂, hz₂, e₂⟩ := c₂ b (by rw [← common]; exact hb) ((le_max_right _ _).trans_lt hbig)
  have h1 := sep z₁ hz₁ z₂ hz₂
  have h2 := dist_triangle z₁ (dir b) z₂
  have h3 := dist_comm z₁ (dir b)
  linarith

end
end CandidateI.Trace.Pieces
