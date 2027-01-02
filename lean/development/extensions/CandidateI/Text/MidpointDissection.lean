import ArticleOne.I4ContactoAngleDissectReplace
import ArticleOne.I4ContactoAngleBoundaryBins
import ArticleOne.I4ContactoAnglePerimeterBound
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Article I, Section 7, the midpoint dissection

"A negative triangle of leg `R` splits into a central positive triangle and three negative triangles of leg `R/2`, and `3(R/2)^σ = R^σ`", `σ = log_2 3`. Iterating `k` times in the negative half
`x > 0, y > 0, x + y < R` of a square of side `R` leaves the area `R² (3/4)^k/2 = R² (t/R)^γ/2`, `t = 2^(-k) R`, `γ = 2 - σ`, outside the positive triangles of leg at least `t`.

* `midpoint`, `entropy`: one step, in the coordinates `(x + y, x - y)` of the development (`Dissection`: pairwise disjoint open triangles inside the given one that cover it up to measure zero).
* `uncovered`: the iterated dissection, in the plane of `(x, y)`.

No external input is used.
-/

set_option autoImplicit false

open I4Contacto I4Contacto.Angles MeasureTheory Set
open scoped ENNReal Classical

namespace CandidateI.Text.MidpointDissection
noncomputable section

theorem mem_pos (T : Triangle) (z : ℝ × ℝ) : z ∈ posSet T ↔ T.c < z.1 ∧ -(T.leg - (z.1 - T.c)) < z.2 - T.v ∧ z.2 - T.v < T.leg - (z.1 - T.c) :=
  and_congr_right fun _ => abs_lt

theorem mem_neg (T : Triangle) (z : ℝ × ℝ) : z ∈ negSet T ↔ z.1 < T.c ∧ -(T.leg - (T.c - z.1)) < z.2 - T.v ∧ z.2 - T.v < T.leg - (T.c - z.1) :=
  and_congr_right fun _ => abs_lt

theorem mem_container (R : ℝ) (z : ℝ × ℝ) : z ∈ container R ↔ (-z.1 < z.2 ∧ z.2 < z.1) ∧ z.1 < R :=
  and_congr_left fun _ => abs_lt

theorem avoid_antidiagonal (a : ℝ) : ∀ᵐ z : ℝ × ℝ ∂area, z.1 - z.2 ≠ a := by
  rw [ae_iff]
  have e : {z : ℝ × ℝ | ¬ z.1 - z.2 ≠ a} = {z : ℝ × ℝ | z.1 - z.2 = a} := by ext z; simp
  have ms : MeasurableSet {z : ℝ × ℝ | z.1 - z.2 = a} := measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  rw [e, area, Measure.prod_apply ms]
  have fiber (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 - z.2 = a} = {x - a} := by
    ext z
    change x - z = a ↔ z ∈ ({x - a} : Set ℝ)
    rw [Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [fiber, measure_singleton, lintegral_zero]

/-- The central positive triangle. -/
def center (R : ℝ) (_ : Unit) : Triangle := ⟨R / 2, 0, R / 2⟩

/-- The three negative triangles of leg `R/2`. -/
def corners (R : ℝ) : Fin 3 → Triangle := ![⟨R / 2, 0, R / 2⟩, ⟨R, R / 2, R / 2⟩, ⟨R, -(R / 2), R / 2⟩]

theorem mem_center {R : ℝ} {u : Unit} {z : ℝ × ℝ} : z ∈ posSet (center R u) ↔ R / 2 < z.1 ∧ z.1 - R < z.2 ∧ z.2 < R - z.1 := by
  rw [mem_pos]
  change (R / 2 < z.1 ∧ -(R / 2 - (z.1 - R / 2)) < z.2 - 0 ∧ z.2 - 0 < R / 2 - (z.1 - R / 2)) ↔ _
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by linarith, by linarith⟩

theorem mem_corners {R : ℝ} {j : Fin 3} {z : ℝ × ℝ} : z ∈ negSet (corners R j) ↔
    (j = 0 ∧ z.1 < R / 2 ∧ -z.1 < z.2 ∧ z.2 < z.1) ∨ (j = 1 ∧ z.1 < R ∧ R - z.1 < z.2 ∧ z.2 < z.1) ∨ (j = 2 ∧ z.1 < R ∧ -z.1 < z.2 ∧ z.2 < z.1 - R) := by
  rw [mem_neg]
  match j with
  | 0 =>
    change (z.1 < R / 2 ∧ -(R / 2 - (R / 2 - z.1)) < z.2 - 0 ∧ z.2 - 0 < R / 2 - (R / 2 - z.1)) ↔ _
    constructor
    · rintro ⟨a, b, c⟩
      exact Or.inl ⟨rfl, a, by linarith, by linarith⟩
    · rintro (⟨-, a, b, c⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      exacts [⟨a, by linarith, by linarith⟩, absurd h (by decide), absurd h (by decide)]
  | 1 =>
    change (z.1 < R ∧ -(R / 2 - (R - z.1)) < z.2 - R / 2 ∧ z.2 - R / 2 < R / 2 - (R - z.1)) ↔ _
    constructor
    · rintro ⟨a, b, c⟩
      exact Or.inr (Or.inl ⟨rfl, a, by linarith, by linarith⟩)
    · rintro (⟨h, -⟩ | ⟨-, a, b, c⟩ | ⟨h, -⟩)
      exacts [absurd h (by decide), ⟨a, by linarith, by linarith⟩, absurd h (by decide)]
  | 2 =>
    change (z.1 < R ∧ -(R / 2 - (R - z.1)) < z.2 - -(R / 2) ∧ z.2 - -(R / 2) < R / 2 - (R - z.1)) ↔ _
    constructor
    · rintro ⟨a, b, c⟩
      exact Or.inr (Or.inr ⟨rfl, a, by linarith, by linarith⟩)
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, a, b, c⟩)
      exacts [absurd h (by decide), absurd h (by decide), ⟨a, by linarith, by linarith⟩]

/-- **Section 7**: "A negative triangle of leg `R` splits into a central positive triangle and three negative triangles of leg `R/2`." Uses: none. -/
theorem midpoint {R : ℝ} (pR : 0 < R) : Dissection (center R) (corners R) R where
  pl _ := half_pos pR
  nl j := by fin_cases j <;> exact half_pos pR
  pSub _ z hz := by
    obtain ⟨a, b, c⟩ := mem_center.mp hz
    exact (mem_container _ _).mpr ⟨⟨by linarith, by linarith⟩, by linarith⟩
  nSub j z hz := by
    refine (mem_container _ _).mpr ?_
    rcases mem_corners.mp hz with ⟨-, a, b, c⟩ | ⟨-, a, b, c⟩ | ⟨-, a, b, c⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  positiveDisjoint i j ne := absurd (Subsingleton.elim i j) ne
  negativeDisjoint i j ne := by
    refine Set.disjoint_left.mpr fun z hz hw => ?_
    rcases mem_corners.mp hz with ⟨h, a, b, c⟩ | ⟨h, a, b, c⟩ | ⟨h, a, b, c⟩ <;>
      rcases mem_corners.mp hw with ⟨h', d, e, f⟩ | ⟨h', d, e, f⟩ | ⟨h', d, e, f⟩ <;>
      first | exact ne (h.trans h'.symm) | linarith
  cross _ j := by
    refine Set.disjoint_left.mpr fun z hz hw => ?_
    obtain ⟨a, b, c⟩ := mem_center.mp hz
    rcases mem_corners.mp hw with ⟨-, d, e, f⟩ | ⟨-, d, e, f⟩ | ⟨-, d, e, f⟩ <;> linarith
  cover := by
    filter_upwards [aeAvoidVertical (R / 2), aeAvoidDiagonal R, avoid_antidiagonal R] with z n1 n2 n3 hz
    obtain ⟨⟨a, b⟩, c⟩ := (mem_container _ _).mp hz
    have neg (j : Fin 3) (h : z ∈ negSet (corners R j)) : z ∈ (⋃ i, posSet (center R i)) ∪ ⋃ j, negSet (corners R j) := Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)
    rcases lt_or_gt_of_ne n1 with h | h
    · refine neg 0 ((mem_neg _ _).mpr ?_)
      dsimp [corners]
      exact ⟨h, by linarith, by linarith⟩
    rcases lt_or_gt_of_ne n2 with h2 | h2
    · rcases lt_or_gt_of_ne n3 with h3 | h3
      · refine Or.inl (Set.mem_iUnion.mpr ⟨(), (mem_pos _ _).mpr ?_⟩)
        dsimp only [center]
        exact ⟨h, by linarith, by linarith⟩
      · refine neg 2 ((mem_neg _ _).mpr ?_)
        dsimp [corners]
        exact ⟨c, by linarith, by linarith⟩
    · refine neg 1 ((mem_neg _ _).mpr ?_)
      dsimp [corners]
      exact ⟨c, by linarith, by linarith⟩

theorem two_rpow : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := Real.rpow_logb two_pos (by norm_num) three_pos

/-- **Section 7**: "`3(R/2)^σ = R^σ`". Uses: none. -/
theorem entropy {R : ℝ} (pR : 0 < R) : 3 * (R / 2) ^ (Real.log 3 / Real.log 2) = R ^ (Real.log 3 / Real.log 2) := by
  rw [Real.div_rpow pR.le two_pos.le, two_rpow]
  ring

/-- After `k` steps there are `3^k` negative triangles of leg `2^(-k) R`, and all positive ones have at least this leg. -/
theorem iterated {R : ℝ} (pR : 0 < R) (k : ℕ) : ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (P : ι → Triangle) (N : κ → Triangle),
    Dissection P N R ∧ (∀ i, R / 2 ^ k ≤ (P i).leg) ∧ (∀ j, (N j).leg = R / 2 ^ k) ∧ Fintype.card κ = 3 ^ k := by
  induction k with
  | zero =>
    have same : negSet ⟨R, 0, R⟩ = container R := by
      ext z
      rw [mem_neg, mem_container]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨⟨by linarith, by linarith⟩, a⟩
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨c, by linarith, by linarith⟩
    exact ⟨Empty, Unit, inferInstance, inferInstance, Empty.elim, fun _ => ⟨R, 0, R⟩,
      ⟨fun i => i.elim, fun _ => pR, fun i => i.elim, fun _ => same.subset, fun i => i.elim, fun i j ne => absurd (Subsingleton.elim i j) ne, fun i => i.elim,
        Filter.Eventually.of_forall fun z hz => Or.inr (Set.mem_iUnion.mpr ⟨(), same.superset hz⟩)⟩,
      fun i => i.elim, fun _ => by simp, by simp⟩
  | succ k ih =>
    obtain ⟨ι, κ, _, _, P, N, d, pos, neg, card⟩ := ih
    have half : R / 2 ^ (k + 1) = R / 2 ^ k / 1 * (1 / 2) := by rw [pow_succ, div_one, ← div_div]; ring
    refine ⟨ι ⊕ (κ × Unit), κ × Fin 3, inferInstance, inferInstance, _, _, replaceDissection d (midpoint one_pos) one_pos, ?_, ?_, ?_⟩
    · rintro (i | ⟨j, u⟩)
      · refine le_trans ?_ (pos i)
        exact div_le_div_of_nonneg_left pR.le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
      · change _ ≤ (N j).leg / 1 * (1 / 2)
        rw [neg j, half]
    · rintro ⟨j, i⟩
      have h : (corners 1 i).leg = 1 / 2 := by fin_cases i <;> rfl
      change (N j).leg / 1 * (corners 1 i).leg = _
      rw [neg j, h, half]
    · rw [Fintype.card_prod, card, Fintype.card_fin, pow_succ]

/-- **Section 7**: "iterate this dissection in the negative half. If only the positive triangles of leg at least `t = 2^(-k) R` are retained, the uncovered area is `R²(3/4)^k/2 = R²(t/R)^γ/2`",
`γ = 2 - log_2 3`. The positive triangle with data `a, b, l` is `x < a, y < b, x + y > a + b - l`; its leg is `l`. Uses: none. -/
theorem uncovered {R : ℝ} (pR : 0 < R) (k : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (a b l : ι → ℝ),
    (∀ i, R / 2 ^ k ≤ l i) ∧ (∀ i, triInterior (a i) (b i) (l i) ⊆ {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < R}) ∧
    Pairwise (fun i j => Disjoint (triInterior (a i) (b i) (l i)) (triInterior (a j) (b j) (l j))) ∧
    area ({z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < R} \ ⋃ i, triInterior (a i) (b i) (l i)) = ENNReal.ofReal (R ^ 2 * (3 / 4) ^ k / 2) ∧
    R ^ 2 * (3 / 4) ^ k / 2 = R ^ 2 * (R / 2 ^ k / R) ^ (2 - Real.log 3 / Real.log 2) / 2 := by
  obtain ⟨ι, κ, _, _, P, N, d, pos, neg, card⟩ := iterated pR k
  have onto (z : ℝ × ℝ) : wx (z.1 + z.2, z.1 - z.2) = z := by
    rw [wxApply]
    ext <;> dsimp only <;> ring
  have same : ∀ T : Triangle, fromXY ((T.c + T.leg + T.v) / 2) ((T.c + T.leg - T.v) / 2) T.leg = T := by
    rintro ⟨c, v, l⟩
    unfold fromXY
    dsimp only
    rw [show (c + l + v) / 2 + (c + l - v) / 2 - l = c by ring, show (c + l + v) / 2 - (c + l - v) / 2 = v by ring]
  have pre (i : ι) : wx ⁻¹' triInterior (((P i).c + (P i).leg + (P i).v) / 2) (((P i).c + (P i).leg - (P i).v) / 2) (P i).leg = posSet (P i) := by
    rw [trianglePreimage, same]
  have whole : wx ⁻¹' {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < R} = container R := by
    ext z
    rw [mem_container, Set.mem_preimage, wxApply]
    change (0 < (z.1 + z.2) / 2 ∧ 0 < (z.1 - z.2) / 2 ∧ (z.1 + z.2) / 2 + (z.1 - z.2) / 2 < R) ↔ _
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨ι, inferInstance, fun i => ((P i).c + (P i).leg + (P i).v) / 2, fun i => ((P i).c + (P i).leg - (P i).v) / 2, fun i => (P i).leg, pos, fun i z hz => ?_, fun i j ne => Set.disjoint_left.mpr fun z hz hw => ?_, ?_, ?_⟩
  · have h : (z.1 + z.2, z.1 - z.2) ∈ container R := d.pSub i (by rw [← pre i, Set.mem_preimage, onto]; exact hz)
    rwa [← whole, Set.mem_preimage, onto] at h
  · have hi : (z.1 + z.2, z.1 - z.2) ∈ posSet (P i) := by
      rw [← pre i, Set.mem_preimage, onto]
      exact hz
    have hj : (z.1 + z.2, z.1 - z.2) ∈ posSet (P j) := by
      rw [← pre j, Set.mem_preimage, onto]
      exact hw
    exact Set.disjoint_left.mp (d.positiveDisjoint ne) hi hj
  · have rest : area (container R \ ⋃ i, posSet (P i)) = ENNReal.ofReal (R ^ 2 * (3 / 4) ^ k) := by
      have e : area (container R \ ⋃ i, posSet (P i)) = area (⋃ j, negSet (N j)) := by
        refine le_antisymm (measure_mono_ae ?_) (measure_mono ?_)
        · filter_upwards [d.cover] with z hz hw
          exact (hz hw.1).resolve_left hw.2
        · refine iUnion_subset fun j z hz => ⟨d.nSub j hz, fun h => ?_⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
          exact Set.disjoint_left.mp (d.cross i j) hi hz
      have meas (j : κ) : MeasurableSet (negSet (N j)) := by
        rw [negSlices]
        exact measurableSlices _ _ _ _ _
      have four : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e, measure_iUnion (f := fun j => negSet (N j)) d.negativeDisjoint meas, tsum_fintype]
      simp only [negArea _ (d.nl _).le, neg, Finset.sum_const, Finset.card_univ, card]
      rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      congr 1
      rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, div_pow, four]
      ring
    have h := areaCoordinates ({z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < R} \ ⋃ i, triInterior (((P i).c + (P i).leg + (P i).v) / 2) (((P i).c + (P i).leg - (P i).v) / 2) (P i).leg)
    rw [Set.preimage_sdiff, Set.preimage_iUnion, whole, Set.iUnion_congr pre, rest] at h
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).mpr h.symm
  · have ratio : R / 2 ^ k / R = (1 / 2 : ℝ) ^ k := by
      rw [div_right_comm, div_self pR.ne', one_div_pow]
    have step : (1 / 2 : ℝ) ^ (2 - Real.log 3 / Real.log 2) = 3 / 4 := by
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_sub two_pos, two_rpow]
      norm_num
    have key : ((1 / 2 : ℝ) ^ k) ^ (2 - Real.log 3 / Real.log 2) = (3 / 4) ^ k := by
      rw [← Real.rpow_natCast (1 / 2) k, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), step, Real.rpow_natCast]
    rw [ratio, key]

end
end CandidateI.Text.MidpointDissection
