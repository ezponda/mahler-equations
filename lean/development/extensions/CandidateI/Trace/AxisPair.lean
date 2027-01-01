import CandidateI.Trace.Examples

/-!
# The example after Proposition 9.3 (`thintest`): the denominator does not decide the trace

Article I, `thin.tex`, after Proposition `thintest`. For two primes `i ≠ j` of the alphabet, both
different from `p`, put `Y = X_i`, `Z = X_j`.
* `(1 - YZ)/((1 - Y)(1 - Z)) = 1/(1 - Y) + 1/(1 - Z) - 1`, a reduced fraction, has its support on
  the two axes; its trace at `p` consists of the two vertices `e_i`, `e_j`.
* `1/((1 - Y)(1 - Z))` has the same denominator, and its trace at `p` is the edge from `e_i` to
  `e_j`.
The printed case is `S = {2, 3, 5}`, `p = 2`, `i = 3`, `j = 5`. Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset I4Base.Operators
open CandidateI.Thin CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.AxisPair
noncomputable section

open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Examples

variable {S : Alphabet}

/-- `1/(1 - X_i)`. -/
def ray (i : S) : RowRing S := geo (axes ![i])

theorem ray_mul (i : S) : ray i * (1 - MvPowerSeries.X i) = 1 := by
  have h := geo_mul (axes_ne ![i])
  rw [Fin.sum_univ_one] at h
  exact h

theorem ray_support (hs : PrimeSet S) (i : S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (ray i) ≠ 0 ↔ ∃ n : ℕ, a = Finsupp.single i n := by
  rw [ray, geo_support hs (axes_ne _)]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n 0, by simp [axes]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨fun _ => n, by simp [axes]⟩

theorem ray_zero (i : S) : MvPowerSeries.coeff 0 (ray i) = 1 := by
  have h := congrArg MvPowerSeries.constantCoeff (ray_mul i)
  rw [map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_X, sub_zero, mul_one] at h
  exact h

/-- `1/(1 - X_i) + 1/(1 - X_j) - 1`. -/
def cross (i j : S) : RowRing S := ray i + ray j - 1

/-- The printed identity, in the form `(1 - X_i)(1 - X_j) · cross = 1 - X_i X_j`. -/
theorem cross_mul (i j : S) :
    (1 - MvPowerSeries.X i) * (1 - MvPowerSeries.X j) * cross i j =
      1 - MvPowerSeries.X i * MvPowerSeries.X j := by
  unfold cross
  linear_combination (1 - MvPowerSeries.X j) * ray_mul i + (1 - MvPowerSeries.X i) * ray_mul j

theorem cross_support (hs : PrimeSet S) (i j : S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (cross i j) ≠ 0 ↔
      (∃ n : ℕ, a = Finsupp.single i n) ∨ ∃ n : ℕ, a = Finsupp.single j n := by
  rw [← ray_support hs i, ← ray_support hs j]
  unfold cross
  by_cases h0 : a = 0
  · subst h0
    have z : ∀ l : S, MvPowerSeries.constantCoeff (ray l) = (1 : K) := fun l => by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact ray_zero l
    simp [z]
  · obtain ⟨m, hm⟩ := geo_nat (axes_ne ![i]) a
    obtain ⟨n, hn⟩ := geo_nat (axes_ne ![j]) a
    have hm' : MvPowerSeries.coeff a (ray i) = m := hm
    have hn' : MvPowerSeries.coeff a (ray j) = n := hn
    rw [map_sub, map_add, MvPowerSeries.coeff_one, ite_eq_right h0, sub_zero, hm', hn']
    have e : ((m : K) + n) = ((m + n : ℕ) : K) := by push_cast; rfl
    rw [e, Nat.cast_ne_zero, Nat.cast_ne_zero, Nat.cast_ne_zero]
    omega

/-- The fraction `(1 - X_i X_j)/((1 - X_i)(1 - X_j))` is reduced. -/
theorem reduced {i j : S} (ne : i ≠ j) :
    IsRelPrime ((1 - X i) * (1 - X j) : MvPolynomial S K) (1 - X i * X j) := by
  have key : ∀ {i j : S}, i ≠ j → IsRelPrime (1 - X i : MvPolynomial S K) (1 - X i * X j) := by
    intro i j ne d h1 h2
    have h3 : d ∣ (1 - X j : MvPolynomial S K) := by
      have h := dvd_sub h2 (h1.mul_left (X j))
      have e : (1 - X i * X j - X j * (1 - X i) : MvPolynomial S K) = 1 - X j := by ring
      rwa [e] at h
    have nz : ∀ l : S, (1 - X l : MvPolynomial S K) ≠ 0 := fun l h0 => by
      have := congrArg constantCoeff h0
      simp at this
    have hd : d ≠ 0 := by
      rintro rfl
      exact nz i (zero_dvd_iff.mp h1)
    have deg : ∀ k l : S, k ≠ l → d ∣ (1 - X l : MvPolynomial S K) → degreeOf k d = 0 := by
      intro k l hkl h
      obtain ⟨c, hc⟩ := h
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact nz l (by rw [hc, mul_zero])
      have e1 : degreeOf k (d * c) = degreeOf k d + degreeOf k c := degreeOf_mul_eq hd hc0
      have e2 : degreeOf k (1 - X l : MvPolynomial S K) ≤ 0 :=
        (degreeOf_sub_le k _ _).trans (by rw [degreeOf_one, degreeOf_X_of_ne hkl, max_self])
      rw [hc, e1] at e2
      omega
    have z : ∀ k, degreeOf k d = 0 := fun k => by
      by_cases h : k = i
      · exact deg k j (h ▸ ne) h3
      · exact deg k i h h1
    have c : d = C (d.coeff 0) := by
      refine MvPolynomial.ext _ _ fun m => ?_
      rw [coeff_C]
      split
      · rename_i h
        rw [h]
      · rename_i h
        by_contra hm
        refine h (Finsupp.ext fun k => ?_)
        have := monomial_le_degreeOf k (mem_support_iff.mpr hm)
        rw [z k] at this
        exact (Nat.le_zero.mp this).symm
    have c0 : d.coeff 0 ≠ 0 := fun h => hd (by rw [c, h, C_0])
    rw [c]
    exact (isUnit_iff_ne_zero.mpr c0).map C
  refine IsRelPrime.mul_left (key ne) ?_
  rw [mul_comm]
  exact key ne.symm

theorem vertex_limiting (hs : PrimeSet S) (θ : Option Label) (i : S) :
    limitingSupport (column θ fun _ : Unit => ray i) = {(Pi.single i 1 : S → ℝ)} := by
  unfold ray
  rw [axes_limiting hs θ ![i], Set.range_unique, convexHull_singleton]
  rfl

/-- **The example after Proposition 9.3, first symbol**: the trace at `p` of
`(1 - X_i X_j)/((1 - X_i)(1 - X_j))` is `{e_i, e_j}`. -/
theorem cross_trace (hs : PrimeSet S) (θ : Option Label) {i j p : S} (hi : p ≠ i) (hj : p ≠ j) :
    trace (column θ fun _ : Unit => cross i j) p =
      {(Pi.single i 1 : S → ℝ), (Pi.single j 1 : S → ℝ)} := by
  have h1 : limitingSupport (column θ fun _ : Unit => cross i j) =
      {(Pi.single i 1 : S → ℝ)} ∪ {(Pi.single j 1 : S → ℝ)} := by
    rw [← vertex_limiting hs θ i, ← vertex_limiting hs θ j]
    simp only [limitingSupport_eq]
    rw [← Fam.limSupport_union]
    congr 1
    simp only [listSupport_column]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, cross_support hs, ray_support hs]
    constructor
    · rintro ⟨u, a, h | h, e⟩
      · exact Or.inl ⟨u, a, h, e⟩
      · exact Or.inr ⟨u, a, h, e⟩
    · rintro (⟨u, a, h, e⟩ | ⟨u, a, h, e⟩)
      · exact ⟨u, a, Or.inl h, e⟩
      · exact ⟨u, a, Or.inr h, e⟩
  ext x
  constructor
  · rintro ⟨h, -⟩
    rwa [h1] at h
  · intro h
    refine ⟨by rw [h1]; exact h, fun _ => ?_⟩
    rcases h with rfl | rfl
    · exact Pi.single_eq_of_ne hi _
    · exact Pi.single_eq_of_ne hj _

/-- **The example after Proposition 9.3, second symbol**: the trace at `p` of
`1/((1 - X_i)(1 - X_j))` is the edge from `e_i` to `e_j`. -/
theorem product_trace (hs : PrimeSet S) (θ : Option Label) {i j p : S} (hi : p ≠ i) (hj : p ≠ j) :
    trace (column θ fun _ : Unit => ray i * ray j) p =
      segment ℝ (Pi.single i 1 : S → ℝ) (Pi.single j 1) := by
  have h1 : limitingSupport (column θ fun _ : Unit => ray i * ray j) =
      segment ℝ (Pi.single i 1 : S → ℝ) (Pi.single j 1) := by
    rw [← xvec_prime hs i, ← xvec_prime hs j,
      ← limSupport_two hs (hs i i.2).two_le (hs j j.2).two_le, limitingSupport_eq,
      listSupport_column]
    congr 1
    ext s
    constructor
    · rintro ⟨-, a, h, rfl⟩
      obtain ⟨x, y, rfl, hx, hy⟩ :=
        (coeff_mul_ne (geo_nat (axes_ne ![i])) (geo_nat (axes_ne ![j])) a).mp h
      obtain ⟨r, rfl⟩ := (ray_support hs i x).mp hx
      obtain ⟨k, rfl⟩ := (ray_support hs j y).mp hy
      exact ⟨r, k, by rw [indexAdd, index_single, index_single]⟩
    · rintro ⟨r, k, rfl⟩
      refine ⟨(), Finsupp.single i r + Finsupp.single j k,
        (coeff_mul_ne (geo_nat (axes_ne ![i])) (geo_nat (axes_ne ![j])) _).mpr
          ⟨_, _, rfl, (ray_support hs i _).mpr ⟨r, rfl⟩, (ray_support hs j _).mpr ⟨k, rfl⟩⟩, ?_⟩
      rw [indexAdd, index_single, index_single]
  ext x
  constructor
  · rintro ⟨h, -⟩
    rwa [h1] at h
  · intro h
    refine ⟨by rw [h1]; exact h, fun _ => ?_⟩
    obtain ⟨a, b, -, -, -, rfl⟩ := h
    simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]

theorem coe_sub (P Q : MvPolynomial S K) :
    ((P - Q : MvPolynomial S K) : RowRing S) = (P : RowRing S) - Q :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom P Q

/-- Both symbols have the common denominator `(1 - X_i)(1 - X_j)`. -/
theorem regular (i j : S) : RegularOperator S (cross i j) ∧ RegularOperator S (ray i * ray j) := by
  have one : constantCoeff ((1 - X i) * (1 - X j) : MvPolynomial S K) = 1 := by simp
  have co : ((1 - X i) * (1 - X j) : MvPolynomial S K) =
      ((1 - MvPowerSeries.X i) * (1 - MvPowerSeries.X j) : RowRing S) := by
    simp [coe_sub]
  refine ⟨⟨1 - X i * X j, _, one, ?_⟩, ⟨1, _, one, ?_⟩⟩
  · rw [co, cross_mul]
    simp [coe_sub]
  · rw [co, MvPolynomial.coe_one]
    linear_combination (ray j * (1 - MvPowerSeries.X j)) * ray_mul i + ray_mul j

end
end CandidateI.Trace.AxisPair
