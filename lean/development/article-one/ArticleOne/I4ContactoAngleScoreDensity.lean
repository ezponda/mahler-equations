import ArticleOne.I4ContactoAngleScoreCut
import ArticleOne.I4ContactoAngleFill
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem pointwiseRetention {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (offsets : Finset ι) (hit bad : Set Ω) (lose : ι → Set Ω)
    (mh : MeasurableSet hit) (mb : MeasurableSet bad)
    (ml : ∀ i ∈ offsets, MeasurableSet (lose i)) {a b c d : ENNReal}
    (lower : a ≤ μ hit) (margin : μ bad ≤ b)
    (pair : ∀ i ∈ offsets, μ (hit ∩ lose i) ≤ c)
    (budget : b+offsets.card*c+d < a) :
    d < μ (hit \ (bad ∪ ⋃ i ∈ offsets, lose i)) := by
  let V := bad ∪ ⋃ i ∈ offsets, lose i
  have vm : MeasurableSet V := mb.union (MeasurableSet.biUnion offsets.countable_toSet ml)
  have sub : hit ∩ V ⊆ bad ∪ ⋃ i ∈ offsets, (hit ∩ lose i) := by
    intro x h
    rcases h.2 with z|z
    · exact Or.inl z
    obtain ⟨i,hi,k⟩ := Set.mem_iUnion₂.mp z
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,h.1,k⟩)
  have ub : μ (hit ∩ V) ≤ μ bad + (offsets.card:ENNReal)*c := by
    refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
    exact (measure_biUnion_finset_le offsets _).trans ((sum_le_sum pair).trans_eq (by simp [nsmul_eq_mul]))
  have ub' := ub.trans (add_le_add_left margin _)
  have mv : NullMeasurableSet (hit ∩ V) μ := (mh.inter vm).nullMeasurableSet
  have e : hit \ V = hit \ (hit ∩ V) := by ext x; simp
  by_contra! h
  rw [e] at h
  have u := (measure_sdiff_le_iff_le_add mv inter_subset_left (measure_ne_top μ _)).mp h
  exact budget.not_ge (lower.trans (u.trans (add_le_add_left ub' _)))

theorem existsManyCentres {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (good : ι → Set Ω)
    (meas : ∀ i ∈ s, MeasurableSet (good i)) {p : ENNReal} {k : ℕ}
    (retained : ∀ i ∈ s, p ≤ μ (good i)) (large : k < s.card*p) :
    ∃ ω : Ω, k < (s.filter fun i => ω ∈ good i).card := by
  let f (i : ι) := (good i).indicator (fun _ => (1:ENNReal))
  have each (ω : Ω) : ∑ i ∈ s, f i ω = ((s.filter fun i => ω ∈ good i).card:ENNReal) := by
    simp only [f,Set.indicator]
    rw [← sum_filter]
    simp
  have e : (∫⁻ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, μ (good i) := by
    rw [lintegral_finsetSum s (fun i hi => measurable_const.indicator (meas i hi))]
    exact sum_congr rfl fun i hi => by rw [lintegral_indicator_const (meas i hi)];simp
  by_contra! h
  have le : (∫⁻ ω, ∑ i ∈ s, f i ω ∂μ) ≤ k := by
    refine (lintegral_mono (g:=fun _ => (k:ENNReal)) (fun ω => ?_)).trans (by simp)
    rw [each]
    exact Nat.cast_le.mpr (h ω)
  have lb : (s.card:ENNReal)*p ≤ ∑ i ∈ s, μ (good i) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum retained
  exact large.not_ge (lb.trans (e ▸ le))
