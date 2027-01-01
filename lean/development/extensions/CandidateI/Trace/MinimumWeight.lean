import CandidateI.Thin.TraceTest
import ArticleOne.I4ContactoResultant

/-!
# The minimum-weight argument (Article I, Section 3, paragraph "Minimum weight")

Let `N/Q` be reduced and `Q F = N` for a power series `F` whose support is finite below every bound
for a real linear weight `φ`. Then the lowest-weight part of `Q` is a nonzero constant:
`Q(0) ≠ 0` and `φ(e) > 0` for every other exponent `e` of `Q` (`minimum_weight`).

The proof is the printed one: Bézout in one variable `X_j` over the fraction field of the others
(`bezout_flat`) gives `A N + B Q = R ≠ 0` without `X_j`, so `Q (A F + B) = R`, and the lowest parts
of the two factors multiply. Here the lowest parts are replaced by a pair of exponents, of least
weight and then of largest `X_j`-degree, whose sum is attained once (`lowest_product`).
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset
open scoped Classical

namespace CandidateI.Trace.MinimumWeight
noncomputable section

/-! ### Bézout in one variable -/

/-- Two polynomials in one variable over a factorial domain without a common factor have a constant
nonzero combination. -/
theorem bezout_univariate {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : Polynomial B} (hf : f ≠ 0) (h : IsRelPrime f g) :
    ∃ (a b : Polynomial B) (r : B), r ≠ 0 ∧ a * f + b * g = Polynomial.C r := by
  let F := FractionRing B
  let ι := algebraMap B F
  have inj : Function.Injective ι := IsFractionRing.injective B F
  have clear : ∀ q : Polynomial F, ∃ (c : B) (q₀ : Polynomial B), c ≠ 0 ∧
      q₀.map ι = Polynomial.C (ι c) * q := by
    intro q
    obtain ⟨c, hc, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) q
    refine ⟨c, _, nonZeroDivisors.ne_zero hc, e.trans ?_⟩
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have hfF : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  -- the images are coprime
  have cop : IsCoprime (f.map ι) (g.map ι) := by
    rw [← isRelPrime_iff_isCoprime]
    rintro d ⟨a', ha'⟩ ⟨b', hb'⟩
    have hd : d ≠ 0 := by
      rintro rfl
      exact hfF (by rw [ha', zero_mul])
    have ha0 : a' ≠ 0 := by
      rintro rfl
      exact hfF (by rw [ha', mul_zero])
    obtain ⟨c₁, a₀, hc₁, ea⟩ := clear a'
    obtain ⟨c₂, b₀, hc₂, eb⟩ := clear b'
    have key : g * (Polynomial.C c₂ * a₀) = f * (Polynomial.C c₁ * b₀) := by
      apply Polynomial.map_injective ι inj
      simp only [Polynomial.map_mul, Polynomial.map_C, ea, eb]
      rw [ha', hb']
      ring
    have hιc₁ : ι c₁ ≠ 0 := (map_ne_zero_iff ι inj).mpr hc₁
    have ha₀ : a₀ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at ea
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hιc₁) ha0 ea.symm
    have hdvd : f ∣ Polynomial.C c₂ * a₀ := h.dvd_of_dvd_mul_left ⟨_, key⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₂) ha₀)
    rw [Polynomial.natDegree_C_mul hc₂, ← Polynomial.natDegree_map_eq_of_injective inj a₀, ea,
      Polynomial.natDegree_C_mul hιc₁, ← Polynomial.natDegree_map_eq_of_injective inj f, ha',
      Polynomial.natDegree_mul hd ha0] at hle
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hd]
      exact_mod_cast (show d.natDegree = 0 by omega))
  obtain ⟨u, v, huv⟩ := cop
  obtain ⟨c₁, u₀, hc₁, eu⟩ := clear u
  obtain ⟨c₂, v₀, hc₂, ev⟩ := clear v
  refine ⟨Polynomial.C c₂ * u₀, Polynomial.C c₁ * v₀, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  apply Polynomial.map_injective ι inj
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eu, ev, map_mul]
  linear_combination (Polynomial.C (ι c₁) * Polynomial.C (ι c₂)) * huv

variable {S : Alphabet}

/-- **Bézout in `X_j`**: `N`, `Q` without a common factor and `Q ≠ 0` have a combination
`A N + B Q = R ≠ 0` without `X_j`. -/
theorem bezout_flat {N Q : MvPolynomial S K} (hQ : Q ≠ 0) (rel : IsRelPrime N Q) (j : S) :
    ∃ A B R : MvPolynomial S K, R ≠ 0 ∧ (∀ a, R.coeff a ≠ 0 → a j = 0) ∧ A * N + B * Q = R := by
  let s := splitX j K
  have rel' : IsRelPrime (s Q) (s N) := by
    refine IsRelPrime.of_map s.symm ?_
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
    exact rel.symm
  obtain ⟨b, a, r, hr, e⟩ := bezout_univariate ((map_ne_zero_iff _ s.injective).mpr hQ) rel'
  refine ⟨s.symm a, s.symm b, s.symm (Polynomial.C r), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ s.symm.injective).mpr (Polynomial.C_ne_zero.mpr hr)
  · intro x hx
    have flat : degreeOf j (s.symm (Polynomial.C r)) = 0 := by
      rw [← splitDeg]
      change (s (s.symm _)).natDegree = 0
      rw [s.apply_symm_apply, Polynomial.natDegree_C]
    exact Nat.eq_zero_of_le_zero
      ((monomial_le_degreeOf j (MvPolynomial.mem_support_iff.mpr hx)).trans_eq flat)
  · apply s.injective
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, add_comm]
    exact e

/-! ### Supports that are finite below every bound -/

/-- The support of `F` is finite below every bound for the weight `φ`. -/
def FiniteBelow (φ : (S →₀ ℕ) →+ ℝ) (F : RowRing S) : Prop :=
  ∀ c : ℝ, {a | MvPowerSeries.coeff a F ≠ 0 ∧ φ a ≤ c}.Finite

theorem FiniteBelow.combination {φ : (S →₀ ℕ) →+ ℝ} {F : RowRing S} (hF : FiniteBelow φ F)
    (A B : MvPolynomial S K) : FiniteBelow φ ((A : RowRing S) * F + B) := by
  intro c
  refine ((A.support.finite_toSet.biUnion fun x _ => (hF (c - φ x)).image (x + ·)).union
    B.support.finite_toSet).subset ?_
  rintro a ⟨ha, hc⟩
  rw [map_add] at ha
  by_cases hB : B.coeff a = 0
  · left
    rw [MvPolynomial.coeff_coe, hB, add_zero] at ha
    obtain ⟨x, y, rfl, hx, hy⟩ := CandidateI.Thin.TraceTest.supp_mul ha
    rw [MvPolynomial.coeff_coe] at hx
    refine Set.mem_iUnion₂.mpr ⟨x, MvPolynomial.mem_support_iff.mpr hx, y, ⟨hy, ?_⟩, rfl⟩
    rw [map_add] at hc
    linarith
  · right
    exact MvPolynomial.mem_support_iff.mpr hB

/-- **The lowest parts multiply.** Let `e` be an exponent of `Q` of least weight and `G ≠ 0` a series
whose support is finite below every bound. Then `Q G` has an exponent `r` whose weight is the sum of
the two least weights, with `r_j ≥ e_j`. -/
theorem lowest_product (φ : (S →₀ ℕ) →+ ℝ) {Q : MvPolynomial S K} {G : RowRing S} (hG : G ≠ 0)
    (fin : FiniteBelow φ G) {e : S →₀ ℕ} (he : Q.coeff e ≠ 0)
    (least : ∀ q, Q.coeff q ≠ 0 → φ e ≤ φ q) (j : S) :
    ∃ r, MvPowerSeries.coeff r ((Q : RowRing S) * G) ≠ 0 ∧ e j ≤ r j ∧
      ∀ g, MvPowerSeries.coeff g G ≠ 0 → φ r ≤ φ e + φ g := by
  -- exponents of `Q` of least weight and then of largest `j`-entry
  obtain ⟨q₁, hq₁, maxQ⟩ := Finset.exists_max_image (Q.support.filter fun q => φ q = φ e)
    (fun q => q j) ⟨e, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr he, rfl⟩⟩
  obtain ⟨hq₁', wq₁⟩ := Finset.mem_filter.mp hq₁
  -- the same for `G`
  obtain ⟨g₀, hg₀⟩ : ∃ g, MvPowerSeries.coeff g G ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hG (MvPowerSeries.ext fun g => by rw [h g, map_zero])
  obtain ⟨T, hT⟩ : ∃ T : Finset (S →₀ ℕ),
      ∀ g, g ∈ T ↔ MvPowerSeries.coeff g G ≠ 0 ∧ φ g ≤ φ g₀ :=
    ⟨(fin (φ g₀)).toFinset, fun g => Set.Finite.mem_toFinset _⟩
  obtain ⟨g₁, hg₁, minG⟩ := Finset.exists_min_image T φ ⟨g₀, (hT g₀).mpr ⟨hg₀, le_rfl⟩⟩
  have leastG : ∀ g, MvPowerSeries.coeff g G ≠ 0 → φ g₁ ≤ φ g := by
    intro g hg
    by_cases h : φ g ≤ φ g₀
    · exact minG g ((hT g).mpr ⟨hg, h⟩)
    · exact ((hT g₁).mp hg₁).2.trans (not_le.mp h).le
  obtain ⟨g₂, hg₂, maxG⟩ := Finset.exists_max_image (T.filter fun g => φ g = φ g₁)
    (fun g => g j) ⟨g₁, Finset.mem_filter.mpr ⟨hg₁, rfl⟩⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (S →₀ ℕ),
      ∀ x, x ∈ A ↔ x ∈ Q.support.filter (fun q => φ q = φ e) ∧ x j = q₁ j :=
    ⟨(Q.support.filter fun q => φ q = φ e).filter fun q => q j = q₁ j,
      fun x => Finset.mem_filter⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (S →₀ ℕ),
      ∀ x, x ∈ B ↔ x ∈ T.filter (fun g => φ g = φ g₁) ∧ x j = g₂ j :=
    ⟨(T.filter fun g => φ g = φ g₁).filter fun g => g j = g₂ j, fun x => Finset.mem_filter⟩
  obtain ⟨q, hq, g, hg, uniq⟩ := UniqueSums.uniqueAdd_of_nonempty (A := A) (B := B)
    ⟨q₁, (hA q₁).mpr ⟨hq₁, rfl⟩⟩ ⟨g₂, (hB g₂).mpr ⟨hg₂, rfl⟩⟩
  obtain ⟨hq', jq⟩ := (hA q).mp hq
  obtain ⟨hq'', wq⟩ := Finset.mem_filter.mp hq'
  obtain ⟨hg', jg⟩ := (hB g).mp hg
  obtain ⟨hg'', wg⟩ := Finset.mem_filter.mp hg'
  have cQ : Q.coeff q ≠ 0 := MvPolynomial.mem_support_iff.mp hq''
  have cG : MvPowerSeries.coeff g G ≠ 0 := ((hT g).mp hg'').1
  refine ⟨q + g, ?_, ?_, fun g' hg' => ?_⟩
  · rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (q, g)]
    · rw [MvPolynomial.coeff_coe]
      exact mul_ne_zero cQ cG
    · rintro ⟨x, y⟩ hxy hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      change x + y = q + g at hxy
      by_contra h
      have hx : Q.coeff x ≠ 0 := by
        have := left_ne_zero_of_mul h
        rwa [MvPolynomial.coeff_coe] at this
      have hy : MvPowerSeries.coeff y G ≠ 0 := right_ne_zero_of_mul h
      have w := congrArg φ hxy
      rw [map_add, map_add, wq, wg] at w
      have h1 := least x hx
      have h2 := leastG y hy
      have wx : φ x = φ e := by linarith
      have wy : φ y = φ g₁ := by linarith
      have mx : x ∈ Q.support.filter fun q => φ q = φ e :=
        Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hx, wx⟩
      have my : y ∈ T.filter fun g => φ g = φ g₁ :=
        Finset.mem_filter.mpr ⟨(hT y).mpr ⟨hy, wy.trans_le ((hT g₁).mp hg₁).2⟩, wy⟩
      have jx := maxQ x mx
      have jy := maxG y my
      have je := DFunLike.congr_fun hxy j
      rw [Finsupp.add_apply, Finsupp.add_apply, jq, jg] at je
      have ex : x j = q₁ j := by omega
      have ey : y j = g₂ j := by omega
      obtain ⟨h3, h4⟩ := uniq ((hA x).mpr ⟨mx, ex⟩) ((hB y).mpr ⟨my, ey⟩) hxy
      exact hne (Prod.ext h3 h4)
    · intro h
      have mem : (q, g) ∈ Finset.HasAntidiagonal.antidiagonal (q + g) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (show (q, g).1 + (q, g).2 = q + g from rfl)
      exact absurd mem h
  · have h1 := maxQ e (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr he, rfl⟩)
    rw [Finsupp.add_apply, jq]
    exact h1.trans (Nat.le_add_right _ _)
  · rw [map_add, wq, wg]
    exact add_le_add le_rfl (leastG g' hg')

/-- **Minimum weight** (label `minweight`). Let `N/Q` be reduced and `F` a formal power series with
`Q F = N`. Suppose that for a real linear weight `φ` on exponents the support of `F` is finite below
every bound. Then the lowest-weight part of `Q` is a nonzero constant: `Q(0) ≠ 0`, and `φ(e) > 0` for
every exponent `e ≠ 0` of `Q`.
Difference: none. -/
theorem minimum_weight {N Q : MvPolynomial S K} {F : RowRing S} (eq : (Q : RowRing S) * F = N)
    (rel : IsRelPrime N Q) (φ : (S →₀ ℕ) →+ ℝ) (fin : FiniteBelow φ F) :
    Q.coeff 0 ≠ 0 ∧ ∀ e, Q.coeff e ≠ 0 → e ≠ 0 → 0 < φ e := by
  have hQ : Q ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.coe_zero, zero_mul] at eq
    have hN : N = 0 := MvPolynomial.coe_injective _ _ (by rw [← eq, MvPolynomial.coe_zero])
    subst hN
    exact not_isUnit_zero (rel dvd_rfl dvd_rfl)
  obtain ⟨e₀, he₀, least⟩ := Finset.exists_min_image Q.support φ
    (MvPolynomial.support_nonempty.mpr hQ)
  -- an exponent of least weight is `0`
  have zero : ∀ e, Q.coeff e ≠ 0 → φ e = φ e₀ → e = 0 := by
    intro e he hw
    by_contra hne
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
    have hj' : e j ≠ 0 := by simpa using hj
    obtain ⟨A, B, R, hR, flat, bez⟩ := bezout_flat hQ rel j
    have prod : (Q : RowRing S) * ((A : RowRing S) * F + B) = R := by
      rw [← bez, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eq]
      ring
    have hG : (A : RowRing S) * F + B ≠ 0 := by
      intro h
      rw [h, mul_zero] at prod
      exact hR (MvPolynomial.coe_injective _ _ (by rw [← prod, MvPolynomial.coe_zero]))
    obtain ⟨r, hr, hj2, -⟩ := lowest_product φ hG (fin.combination A B) he
      (fun q hq => hw.trans_le (least q (MvPolynomial.mem_support_iff.mpr hq))) j
    rw [prod, MvPolynomial.coeff_coe] at hr
    have := flat r hr
    omega
  have he₀' : Q.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
  have z := zero e₀ he₀' rfl
  subst z
  refine ⟨he₀', fun e he hne => ?_⟩
  have h1 := least e (MvPolynomial.mem_support_iff.mpr he)
  rw [map_zero] at h1
  refine lt_of_le_of_ne h1 fun h => hne (zero e he ?_)
  rw [map_zero, ← h]

end
end CandidateI.Trace.MinimumWeight
