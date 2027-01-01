import ArticleOne.I4ContactoAngleDissection
open MeasureTheory Real Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def rectWV (x y W D : ℝ) : Set (ℝ × ℝ) :=
  {z | (z.1+z.2)/2 ∈ Set.Icc x (x+W) ∧ (z.1-z.2)/2 ∈ Set.Icc y (y+D)}

lemma stripInBox (T : Triangle) (t : ℝ) :
    stripSet T t ⊆ rectWV ((T.c+T.v-T.leg)/2) ((T.c-T.v-T.leg)/2) T.leg T.leg := by
  intro z hz
  change Strip T t z.1 z.2 at hz
  obtain ⟨a,_,_,b⟩ := hz
  rw [abs_lt] at b
  exact ⟨⟨by linarith [b.1],by linarith [b.2]⟩,⟨by linarith [b.2],by linarith [b.1]⟩⟩

/-- Charging the covered portions of disjoint reflected strips to the final tips. -/
theorem stripCharge {ι : Type} (s u : Finset ι) (T : ι → Triangle) {t : ℝ}
    (pt : 0 ≤ t) (ht : ∀ i ∈ s, t ≤ (T i).leg)
    (hu : ∀ i ∈ u, 0 ≤ (T i).leg)
    (sep : ∀ i ∈ s, ∀ j ∈ s ∪ u, i ≠ j → Separate (T i) (T j))
    (Q : Set (ℝ × ℝ)) (inside : ∀ i ∈ s, stripSet (T i) t ⊆ Q) :
    ENNReal.ofReal (∑ i ∈ s, (2*(T i).leg*t-t^2)) ≤
      area (Q \ ⋃ j ∈ u, posSet (T j)) + ENNReal.ofReal ((u.card:ℝ)*t^2) := by
  classical
  let V := ⋃ i ∈ s, stripSet (T i) t
  let endPieces := ⋃ j ∈ u, posTip (T j) t
  have v : V ⊆ (Q \ ⋃ j ∈ u, posSet (T j)) ∪ endPieces := by
    intro z hz
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hz
    by_cases hz' : z ∈ ⋃ j ∈ u, posSet (T j)
    · obtain ⟨j,hj,b⟩ := Set.mem_iUnion₂.mp hz'
      have ne : i ≠ j := by
        rintro rfl
        exact (not_lt_of_ge h.1.le) (sub_neg.mpr b.1)
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨j,hj,b,(lastTip (sep i hi j (mem_union_right _ hj) ne) h b).2⟩)
    exact Or.inl ⟨inside i hi h,hz'⟩
  have dis : (s : Set ι).PairwiseDisjoint (fun i => stripSet (T i) t) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro z a b
    rcases le_total (T i).c (T j).c with h|h
    · exact stripDisjoint (sep i hi j (mem_union_left _ hj) ne) h a b
    exact stripDisjoint (sep j hj i (mem_union_left _ hi) ne.symm) h b a
  have left : area V = ENNReal.ofReal (∑ i ∈ s, (2*(T i).leg*t-t^2)) := by
    unfold V
    rw [measure_biUnion_finset dis (fun i _ => measurableStrip _ _),ENNReal.ofReal_sum_of_nonneg]
    · exact sum_congr rfl fun i hi => stripMeasure _ pt (ht i hi)
    exact fun i hi => by nlinarith [mul_le_mul_of_nonneg_right (ht i hi) pt]
  rw [← left]
  refine (measure_mono v).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  refine (measure_biUnion_finset_le u _).trans ?_
  have h (i) (hi : i ∈ u) : area (posTip (T i) t) ≤ ENNReal.ofReal (t^2) := by
    rw [posTipMeasure _ pt (hu i hi)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_min pt (hu i hi)) (min_le_left _ _) 2)
  exact (sum_le_sum h).trans (by
    simp [ENNReal.ofReal_mul (Nat.cast_nonneg _),nsmul_eq_mul])
