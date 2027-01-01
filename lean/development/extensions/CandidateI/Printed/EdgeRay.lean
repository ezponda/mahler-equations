import CandidateI.Printed.EdgeDetection

/-!
# Lemma 5.3 (`edgedetection`): the statement for a list

See `CandidateI.Printed.EdgeDetection`. Here the list is `f_i`, `i ∈ I`, with entries `f_i l = num i l / D`
over a common denominator, `D(0) = 1`; `σ` bounds the slopes of the nonconstant monomials of `D` and is
attained at `m₀`; `v = 𝐛₀/a₀`. The hypothesis `fast` is the property of `𝐟_*` in the text: every nonzero
combination has slope `σ`, that is, some entry has a reduced denominator with a nonconstant monomial of
slope `σ`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed

open Slopes

variable {S : Alphabet}

/-- `L(𝐛) = ∑_{j ≠ p} b_j log j`, for the index `m = (a, 𝐛)`. -/
def slowLog (p : S) (m : S →₀ ℕ) : ℝ := ∑ q ∈ Finset.univ.erase p, (m q : ℝ) * Real.log (q : ℕ)

/-- The weights `L(𝐛) - σ a` of the printed proof. -/
def edgeWeight (p : S) (σ : ℝ) (q : S) : ℝ := if q = p then -σ else Real.log (q : ℕ)

theorem wt_edge (p : S) (σ : ℝ) (m : S →₀ ℕ) : wt (edgeWeight p σ) m = slowLog p m - σ * m p := by
  rw [wt, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), edgeWeight, ite_eq_left rfl, slowLog]
  have : ∑ q ∈ Finset.univ.erase p, (m q : ℝ) * edgeWeight p σ q =
      ∑ q ∈ Finset.univ.erase p, (m q : ℝ) * Real.log (q : ℕ) :=
    Finset.sum_congr rfl fun q hq => by rw [edgeWeight, ite_eq_right (Finset.ne_of_mem_erase hq)]
  rw [this]
  ring

theorem log_pos_of_prime (hS : PrimeSet S) (q : S) : 0 < Real.log (q : ℕ) :=
  Real.log_pos (by exact_mod_cast (hS q q.2).one_lt)

theorem log_index_sum (hS : PrimeSet S) (m : S →₀ ℕ) :
    Real.log (index S m : ℝ) = ∑ q : S, (m q : ℝ) * Real.log (q : ℕ) := by
  rw [index, Nat.cast_prod, Real.log_prod fun q _ => by
    exact_mod_cast pow_ne_zero _ (hS q q.2).ne_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

/-- Two indices of the same slope have proportional exponents, by unique factorization. So the vector
`𝐯 = 𝐛/a` does not depend on the maximizing monomial. -/
theorem direction (hS : PrimeSet S) (p : S) {σ : ℝ} {m m₀ : S →₀ ℕ} (hm : slowLog p m = σ * m p)
    (h₀ : slowLog p m₀ = σ * m₀ p) (q : S) : m₀ p * m q = m p * m₀ q := by
  have full (m : S →₀ ℕ) : ∑ q : S, (m q : ℝ) * Real.log (q : ℕ) =
      (m p : ℝ) * Real.log (p : ℕ) + slowLog p m :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
  have scale (c : ℕ) (m : S →₀ ℕ) : Real.log (index S (c • m) : ℝ) = c * Real.log (index S m : ℝ) := by
    rw [log_index_sum hS, log_index_sum hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring
  have logs : Real.log (index S (m₀ p • m) : ℝ) = Real.log (index S (m p • m₀) : ℝ) := by
    rw [scale, scale, log_index_sum hS, log_index_sum hS, full, full, hm, h₀]
    ring
  have pos (m : S →₀ ℕ) : (0 : ℝ) < index S m := by exact_mod_cast indexPos hS m
  have eq := Real.log_injOn_pos (Set.mem_Ioi.mpr (pos _)) (Set.mem_Ioi.mpr (pos _)) logs
  have := DFunLike.congr_fun (indexInj hS (Nat.cast_injective (R := ℝ) eq)) q
  simpa only [Finsupp.smul_apply, smul_eq_mul] using this

/-- An index of weight zero other than the origin contains `X_p`. -/
theorem first_pos (hS : PrimeSet S) (p : S) {σ : ℝ} {m : S →₀ ℕ} (ne : m ≠ 0)
    (hm : slowLog p m = σ * m p) : 0 < m p := by
  refine Nat.pos_of_ne_zero fun z => ne ?_
  rw [z, Nat.cast_zero, mul_zero, slowLog, Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
    mul_nonneg (Nat.cast_nonneg _) (log_pos_of_prime hS q).le] at hm
  ext q
  by_cases hq : q = p
  · rw [hq, z, Finsupp.zero_apply]
  · have := (mul_eq_zero.mp (hm q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩))).resolve_right
      (log_pos_of_prime hS q).ne'
    exact Nat.cast_eq_zero.mp this

/-- **Lemma 5.3 (`edgedetection`).** The norm is the maximum of the coordinates `q ≠ p`.
Uses: none. -/
theorem edge_detection (hS : PrimeSet S) (p : S) {I L : Type} [Fintype I] [Fintype L]
    (f : I → L → RowRing S) (D : MvPolynomial S K) (unit : constantCoeff D = 1)
    (num : I → L → MvPolynomial S K) (entries : ∀ i l, (D : RowRing S) * f i l = num i l) (σ : ℝ)
    (slope : ∀ m ∈ D.support, slowLog p m ≤ σ * m p) (m₀ : S →₀ ℕ) (pos : 0 < m₀ p)
    (attained : slowLog p m₀ = σ * m₀ p)
    (fast : ∀ c : I → K, c ≠ 0 → ∃ (l : L) (D' N' : MvPolynomial S K),
      (D' : RowRing S) * ∑ i, c i • f i l = N' ∧ IsRelPrime D' N' ∧
      ∃ m ∈ D'.support, m ≠ 0 ∧ slowLog p m = σ * m p) :
    ∃ J n₀ : ℕ, 1 ≤ J ∧ 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → ∀ c : I → K, c ≠ 0 →
      ∃ (l : L) (m : S →₀ ℕ), MvPowerSeries.coeff m (∑ i, c i • f i l) ≠ 0 ∧
        (n : ℤ) - J ≤ m p ∧ m p < n ∧
        ∀ q ≠ p, |(m q : ℝ) - n * ((m₀ q : ℝ) / m₀ p)| ≤ J := by
  let w := edgeWeight p σ
  let v : S → ℝ := fun q => (m₀ q : ℝ) / m₀ p
  have hw : ∀ q ≠ p, 0 ≤ w q := fun q hq => by
    change 0 ≤ edgeWeight p σ q
    rw [edgeWeight, ite_eq_right hq]
    exact (log_pos_of_prime hS q).le
  have zero_iff (m : S →₀ ℕ) : wt w m = 0 ↔ slowLog p m = σ * m p := by
    rw [wt_edge, sub_eq_zero]
  have ray (m : S →₀ ℕ) (z : wt w m = 0) (q : S) : (m q : ℝ) = m p * v q := by
    have e : (m₀ p : ℝ) * m q = m p * m₀ q := by
      exact_mod_cast direction hS p ((zero_iff m).mp z) attained q
    have : (m₀ p : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    change (m q : ℝ) = m p * ((m₀ q : ℝ) / m₀ p)
    field_simp
    linarith
  have slopeD : ∀ m ∈ D.support, wt w m ≤ 0 := fun m hm => by
    rw [wt_edge, sub_nonpos]
    exact slope m hm
  have D0 : D ≠ 0 := by rintro rfl; simp at unit
  let δ := ∑ i, ∑ l, (num i l).totalDegree
  -- one window for each irreducible factor
  have each (P : MvPolynomial S K) : ∃ J : ℕ, (Irreducible P ∧ P.coeff 0 ≠ 0 ∧
      (∀ m ∈ P.support, wt w m ≤ 0) ∧ ∃ m ∈ P.support, m ≠ 0 ∧ wt w m = 0) →
      ∀ n, J ≤ n → ∀ N : MvPolynomial S K, N.totalDegree ≤ δ → ¬P ∣ N → ∀ H : RowRing S,
      (P : RowRing S) * H = N → ∃ m, MvPowerSeries.coeff m H ≠ 0 ∧ m p < n ∧ n ≤ m p + J ∧
        ∀ q ≠ p, |(m q : ℝ) - n * v q| ≤ J := by
    by_cases h : Irreducible P ∧ P.coeff 0 ≠ 0 ∧ (∀ m ∈ P.support, wt w m ≤ 0) ∧
        ∃ m ∈ P.support, m ≠ 0 ∧ wt w m = 0
    · obtain ⟨hP, P0, sP, m, hm, ne, z⟩ := h
      obtain ⟨J, hJ⟩ := window hP P0 hw sP (fun m _ z q _ => ray m z q) hm z
        (first_pos hS p ne ((zero_iff m).mp z)) δ
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose J hJ using each
  let T := (UniqueFactorizationMonoid.factors D).toFinset
  let J₁ := ∑ P ∈ T, J P
  let J₂ := J₁ + D.totalDegree + 1
  refine ⟨J₂, J₂, by omega, by omega, fun n hn c hc => ?_⟩
  obtain ⟨l, D', N', eq, coprime, m, hm, mne, mw⟩ := fast c hc
  let F : RowRing S := ∑ i, c i • f i l
  let M : MvPolynomial S K := ∑ i, c i • num i l
  have eM : (D : RowRing S) * F = M := by
    have hom : ((∑ i, c i • num i l : MvPolynomial S K) : RowRing S) =
        ∑ i, c i • (num i l : RowRing S) := by
      change I4Base.Operators.rowInclusion S (∑ i, c i • num i l) = _
      simp only [map_sum, map_smul]
      rfl
    change (D : RowRing S) * ∑ i, c i • f i l = ((∑ i, c i • num i l : MvPolynomial S K) : RowRing S)
    rw [hom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, entries]
  -- the reduced denominator divides the common one
  have cross : D' * M = D * N' := by
    apply coe_injective S K
    rw [coe_mul, coe_mul, ← eM, ← eq]
    exact mul_left_comm _ _ _
  obtain ⟨G, hG⟩ : D' ∣ D := coprime.dvd_of_dvd_mul_right ⟨M, cross.symm⟩
  have units : D'.coeff 0 ≠ 0 ∧ G.coeff 0 ≠ 0 := by
    have : D'.coeff 0 * G.coeff 0 = 1 := by
      have h := unit
      rw [hG, map_mul] at h
      exact h
    exact mul_ne_zero_iff.mp (this ▸ one_ne_zero)
  have D'0 : D' ≠ 0 := by rintro rfl; exact units.1 (zero_coeff 0)
  have G0 : G ≠ 0 := by rintro rfl; exact units.2 (zero_coeff 0)
  have slope' : ∀ m ∈ D'.support, wt w m ≤ 0 :=
    factor_slope p D'0 units.2 (by rw [← hG]; exact slopeD)
  -- an irreducible factor of slope `σ`
  obtain ⟨P, hP, dvdP, u, hu, uz, une⟩ : ∃ P : MvPolynomial S K, Irreducible P ∧ P ∣ D' ∧
      ∃ u ∈ P.support, wt w u = 0 ∧ u ≠ 0 := by
    by_contra! none
    exact mne (weight_zero_factor p D' units.1 slope' (fun P hP dvd u hu z => none P hP dvd u hu z)
      m hm ((zero_iff m).mpr mw))
  obtain ⟨P₀, hP₀, assoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd D0 hP
    (dvdP.trans ⟨G, hG⟩)
  have irr₀ : Irreducible P₀ := assoc.irreducible hP
  obtain ⟨G', hG'⟩ : P₀ ∣ D' := assoc.dvd_iff_dvd_left.mp dvdP
  have units₀ : P₀.coeff 0 ≠ 0 ∧ G'.coeff 0 ≠ 0 := by
    have h : D'.coeff 0 = P₀.coeff 0 * G'.coeff 0 := by
      rw [hG']
      exact map_mul (constantCoeff (R := K) (σ := S)) P₀ G'
    exact mul_ne_zero_iff.mp (h ▸ units.1)
  have G'0 : G' ≠ 0 := by rintro rfl; exact units₀.2 (zero_coeff 0)
  have slope₀ : ∀ m ∈ P₀.support, wt w m ≤ 0 :=
    factor_slope p irr₀.ne_zero units₀.2 (by rw [← hG']; exact slope')
  have hu₀ : u ∈ P₀.support := by
    obtain ⟨e, he⟩ := assoc
    obtain ⟨k, hk, ek⟩ := isUnit_iff_eq_C_of_isReduced.mp e.isUnit
    rw [mem_support_iff, ← he, ek, mul_comm, coeff_C_mul]
    exact mul_ne_zero hk.ne_zero (mem_support_iff.mp hu)
  have nd : ¬P₀ ∣ N' := fun h => irr₀.not_isUnit (coprime ⟨G', hG'⟩ h)
  have N'0 : N' ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
  have degN : N'.totalDegree ≤ δ := by
    have e : M = G * N' := by
      refine mul_left_cancel₀ D'0 (cross.trans ?_)
      rw [hG, mul_assoc]
    have h1 : N'.totalDegree ≤ M.totalDegree := by
      rw [e, totalDegree_mul_of_isDomain G0 N'0]
      exact Nat.le_add_left _ _
    refine h1.trans (totalDegree_finsetSum_le fun i _ => ?_)
    refine (totalDegree_smul_le _ _).trans ?_
    exact (Finset.single_le_sum (f := fun l => (num i l).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum
        (f := fun i => ∑ l, (num i l).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have degG' : G'.totalDegree ≤ D.totalDegree := by
    rw [hG, hG', totalDegree_mul_of_isDomain (mul_ne_zero irr₀.ne_zero G'0) G0,
      totalDegree_mul_of_isDomain irr₀.ne_zero G'0]
    omega
  have hH : (P₀ : RowRing S) * ((G' : RowRing S) * F) = N' := by
    rw [← mul_assoc, ← coe_mul, ← hG']
    exact eq
  have small : J P₀ ≤ J₁ := Finset.single_le_sum (f := J) (fun _ _ => Nat.zero_le _)
    (Multiset.mem_toFinset.mpr hP₀)
  obtain ⟨r, hr, rn, nr, near⟩ := hJ P₀ ⟨irr₀, units₀.1, slope₀, u, hu₀, une, uz⟩ n (by omega) N' degN nd
    _ hH
  rw [MvPowerSeries.coeff_mul] at hr
  obtain ⟨⟨g, s⟩, hgs, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  have e : g + s = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hgs
  have hg : G'.coeff g ≠ 0 := by
    have := left_ne_zero_of_mul ne
    rwa [coeff_coe] at this
  have gd (q : S) : g q ≤ D.totalDegree := (entry_le_degree g q).trans (degree_le degG' hg)
  have ent (q : S) : g q + s q = r q := by rw [← e, Finsupp.add_apply]
  have h1 := gd p
  have h2 := ent p
  refine ⟨l, s, right_ne_zero_of_mul ne, by omega, by omega, fun q hq => ?_⟩
  have b := near q hq
  have cast : (r q : ℝ) = g q + s q := by exact_mod_cast (ent q).symm
  have e3 : (s q : ℝ) - n * v q = ((r q : ℝ) - n * v q) + -(g q : ℝ) := by rw [cast]; ring
  change |(s q : ℝ) - n * v q| ≤ _
  rw [e3]
  have small' : |(-(g q : ℝ))| ≤ (D.totalDegree : ℝ) := by
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast gd q
  refine (abs_add_le _ _).trans ((add_le_add b small').trans ?_)
  exact_mod_cast (by omega : J P₀ + D.totalDegree ≤ J₂)

end CandidateI.Printed
