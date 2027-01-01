import ArticleOne.I4ContactoAngleStripArea
open MeasureTheory Real
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

def posTip (T : Triangle) (t : ℝ) : Set (ℝ × ℝ) :=
  {z | Inside T z.1 z.2 ∧ T.c+T.leg-z.1 < t}

def negTip (T : Triangle) (t : ℝ) : Set (ℝ × ℝ) :=
  {z | Negative T z.1 z.2 ∧ T.c-z.1 < t}

theorem posTipMeasure (T : Triangle) {t : ℝ} (pt : 0 ≤ t) (pL : 0 ≤ T.leg) :
    area (posTip T t) = ENNReal.ofReal ((min t T.leg)^2) := by
  let d := min t T.leg
  have e : posTip T t = slices (T.c+T.leg-d) (T.c+T.leg) T.v (-1) (T.leg+T.c) := by
    ext z
    change (T.c < z.1 ∧ |z.2-T.v| < T.leg-(z.1-T.c)) ∧ T.c+T.leg-z.1 < t ↔
      (T.c+T.leg-d < z.1 ∧ z.1 < T.c+T.leg) ∧ |z.2-T.v| < -1*z.1+(T.leg+T.c)
    have h := abs_nonneg (z.2-T.v)
    by_cases q : t ≤ T.leg
    · rw [show d=t from min_eq_left q]
      constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> (constructor <;> try constructor) <;> linarith
    · rw [show d=T.leg from min_eq_right (le_of_not_ge q)]
      constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> (constructor <;> try constructor) <;> linarith
  have pd : 0 ≤ d := le_min pt pL
  rw [e,sliceMeasure (by linarith) (fun _ hx => by linarith [hx.2])]
  change _ = ENNReal.ofReal (d^2)
  congr 1
  ring

theorem negTipMeasure (T : Triangle) {t : ℝ} (pt : 0 ≤ t) (pL : 0 ≤ T.leg) :
    area (negTip T t) = ENNReal.ofReal (2*T.leg*(min t T.leg)-(min t T.leg)^2) := by
  let d := min t T.leg
  have e : negTip T t = slices (T.c-d) T.c T.v 1 (T.leg-T.c) := by
    ext z
    change (z.1 < T.c ∧ |z.2-T.v| < T.leg-(T.c-z.1)) ∧ T.c-z.1 < t ↔
      (T.c-d < z.1 ∧ z.1 < T.c) ∧ |z.2-T.v| < 1*z.1+(T.leg-T.c)
    have h := abs_nonneg (z.2-T.v)
    by_cases q : t ≤ T.leg
    · rw [show d=t from min_eq_left q]
      constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> (constructor <;> try constructor) <;> linarith
    · rw [show d=T.leg from min_eq_right (le_of_not_ge q)]
      constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> (constructor <;> try constructor) <;> linarith
  have pd : 0 ≤ d := le_min pt pL
  have le : d ≤ T.leg := min_le_right _ _
  rw [e,sliceMeasure (by linarith) (fun _ hx => by linarith [hx.1])]
  change _ = ENNReal.ofReal (2*T.leg*d-d^2)
  congr 1
  ring

theorem negTipBound (T : Triangle) {t : ℝ} (pt : 0 ≤ t) (pL : 0 ≤ T.leg) :
    area (negTip T t) ≤ ENNReal.ofReal (min (2*T.leg*t) (T.leg^2)) := by
  rw [negTipMeasure T pt pL]
  apply ENNReal.ofReal_le_ofReal
  exact le_min (by nlinarith [mul_le_mul_of_nonneg_left (min_le_left t T.leg) pL])
    (by nlinarith [sq_nonneg (T.leg-min t T.leg)])

theorem stripMeasureAll (T : Triangle) {t : ℝ} (pt : 0 ≤ t) (pL : 0 ≤ T.leg) :
    area (stripSet T t) = ENNReal.ofReal
      (if t ≤ T.leg then 2*T.leg*t-t^2 else if t ≤ 2*T.leg then (2*T.leg-t)^2 else 0) := by
  split_ifs with h h'
  · exact stripMeasure T pt h
  · have eq : stripSet T t = slices (T.c-T.leg) (T.c+T.leg-t) T.v 1 (T.leg-T.c) := by
      ext z
      change Strip T t z.1 z.2 ↔ (T.c-T.leg < z.1 ∧ z.1 < T.c+T.leg-t) ∧ _
      unfold Strip
      have p := abs_nonneg (z.2-T.v)
      constructor
      · rintro ⟨a,b,c,d⟩
        exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
      rintro ⟨⟨a,b⟩,c⟩
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    rw [eq,sliceMeasure (by linarith) (fun _ hx => by linarith [hx.1])]
    congr 1
    ring
  have eq : stripSet T t = ∅ := by
    ext z
    change Strip T t z.1 z.2 ↔ False
    unfold Strip
    have p := abs_nonneg (z.2-T.v)
    exact ⟨fun y => by linarith [y.2.1,y.2.2.2],False.elim⟩
  rw [eq,measure_empty,ENNReal.ofReal_zero]
