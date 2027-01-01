import ArticleOne.I4DescensoScalarStep
import ArticleOne.I4DescensoAllPlaces

namespace I4Descenso.Scalar
open ArticleI NumberField PowerSeries Finset Mesh
open scoped Classical
noncomputable section

variable {S : Alphabet} {I : Type} [Fintype I]

def infiniteColumns (A : Data S I) := {i : I // (supportedWeights A i).Infinite}

instance infiniteColumnsFintype (A : Data S I) : Fintype (infiniteColumns A) := by
  unfold infiniteColumns
  infer_instance

def trimmed (A : Data S I) : Data S (infiniteColumns A) :=
  ⟨fun i => A.kind i.val,fun i => A.c i.val,fun i => A.supported i.val⟩

omit [Fintype I] in
theorem trimmedGrowth {A : Data S I} {p : ℕ} (h : A.WeightBound p) :
    (trimmed A).WeightBound p := by
  intro X
  obtain ⟨d,pos,le,read⟩ := h X
  exact ⟨d,pos,le,fun i => read i.val⟩

omit [Fintype I] in
theorem trimmedDistinct {A : Data S I} (h : Function.Injective A.kind) :
    Function.Injective (trimmed A).kind :=
  fun _ _ eq => Subtype.ext (h eq)

omit [Fintype I] in
theorem trimmedInfinite (A : Data S I) (i : infiniteColumns A) :
    (supportedWeights (trimmed A) i).Infinite := i.property

omit [Fintype I] in
theorem input_trimmed (A : Data S I) (i : infiniteColumns A) :
    input (trimmed A).columns i = input A.columns i.val := rfl

omit [Fintype I] in
/-- A column with finitely many supported nonzero weights lies in the historical
seed space, using the finite sum of its dilated seeds. -/
theorem finiteColumnSeedSpace (A : Data S I) (i : I) (finite : (supportedWeights A i).Finite) :
    embeddedInput A i ∈ seedSpace := by
  let F := finite.toFinset
  let h := seedSeries (A.kind i)
  let c (s : ℕ) := algebraMap ℚ ArticleI.K (A.c i s)
  have read (s : ℕ) : s ∈ F ↔ s ∈ supportedWeights A i := finite.mem_toFinset
  have eq : embeddedInput A i = ∑ s ∈ F, c s • V s h := by
    rw [embeddedInput_weighted]
    apply PowerSeries.ext
    intro n
    rw [weightedSeries,PowerSeries.coeff_mk,map_sum]
    simp only [PowerSeries.coeff_smul,smul_eq_mul]
    let r s := c s * PowerSeries.coeff n (V s h)
    change ∑ s ∈ Plan.allowed S n, r s = ∑ s ∈ F, r s
    have left : ∑ s ∈ (Plan.allowed S n ∩ F), r s = ∑ s ∈ Plan.allowed S n, r s := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro s hs ht
      have m := (Finset.mem_filter.mp hs).2
      have zero : A.c i s = 0 := by
        by_contra hn
        exact ht (mem_inter.mpr ⟨hs,(read s).mpr ⟨m.1,m.2,hn⟩⟩)
      simp [r,c,zero]
    have right : ∑ s ∈ (Plan.allowed S n ∩ F), r s = ∑ s ∈ F, r s := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro s hs ht
      obtain ⟨pos,smooth,_⟩ := (read s).mp hs
      have large : n < s := by
        by_contra hn
        exact ht (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),pos,smooth⟩,hs⟩)
      have zn : PowerSeries.coeff n (V s h) = 0 := by
        rw [V,PowerSeries.coeff_mk]
        by_cases nz : n = 0
        · subst n
          simpa only [Nat.dvd_zero,ite_eq_left,Nat.zero_div,PowerSeries.coeff_zero_eq_constantCoeff_apply]
            using (seedSpaceAllowed (seedSeries_mem (A.kind i))).1
        · rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) large)]
      simp [r,zn]
    exact left.symm.trans right
  rw [eq]
  apply seedSpace.sum_mem
  intro s hs
  exact seedSpace.smul_mem _ (dilateMem ((read s).mp hs).1 (seedSeries_mem _))

section Values

variable {K₀ : Type} [Field K₀] [NumberField K₀]
variable {p : ℕ} {A : Data S I}

theorem finiteColumnAlgebraic (growth : A.WeightBound p) (i : I)
    (finite : (supportedWeights A i).Finite) (α : K₀) (v : Place K₀)
    (ne : α ≠ 0) (lt : mag v α < 1) : IsAlgebraic ℚ (completedValue (input A.columns) α v i) := by
  let _ : IsAlgClosed ArticleI.K := (IsAlgClosed.algebraicClosure_eq_bot_iff ArticleI.K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  let j : K₀ →ₐ[ℚ] ArticleI.K := IsAlgClosed.lift
  obtain ⟨σ,restriction⟩ := evaluationEmbedding v j.toRingHom
  let _ := charZero_of_injective_ringHom σ.injective
  let ψ := evaluationInclusion v
  let φ := completionEmbedding v
  let z := j α
  have point : σ z = ψ (φ α) := DFunLike.congr_fun restriction α
  obtain ⟨C,cost⟩ := inputCost A growth
  have normφ (a : K₀) : ‖φ a‖ = mag v a := norm_completionEmbedding v a
  have conv := (SeriesCost.atPlace (cost i) v φ normφ).summable (α := φ α)
    (by positivity) ((normφ α).symm ▸ mag_pos v ne) ((normφ α).symm ▸ lt)
  have terms (n : ℕ) : Specialization.term σ (embeddedInput A i) (σ z) n =
      ψ (termAt (φ α) (input A.columns i) n) := by
    simp only [Specialization.term,embeddedInput,PowerSeries.coeff_map,termAt,point,
      map_mul,map_pow,map_ratCast]
    congr 1
    exact map_ratCast σ _
  have extConv : Summable (fun n => ‖Specialization.term σ (embeddedInput A i) (σ z) n‖) := by
    simpa only [terms,ψ,norm_evaluationInclusion] using conv
  have iso : Isometry ψ := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact norm_evaluationInclusion v (x-y)
  have hs : HasSum (fun n => ψ (termAt (φ α) (input A.columns i) n))
      (ψ (completedValue (input A.columns) α v i)) :=
    conv.of_norm.hasSum.map ψ iso.continuous
  rw [← funext terms] at hs
  obtain ⟨N,B,hrep⟩ := (seedSpaceAllowed (finiteColumnSeedSpace A i finite)).2
  obtain ⟨k,hk⟩ := Specialization.rationalValue σ
    (show embeddedInput A i ∈ rational from ⟨N,B,hrep.1⟩) extConv
  apply (isAlgebraic_algHom_iff ψ.toRatAlgHom ψ.injective).mp
  change IsAlgebraic ℚ (ψ (completedValue (input A.columns) α v i))
  have hv := hs.tsum_eq
  change Specialization.value σ (embeddedInput A i) (σ z) = _ at hv
  rw [← hv,hk]
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) k).algHom σ.toRatAlgHom

/-- Removing the finitely supported columns changes each local sum by an
algebraic value in that very completion. -/
theorem trimmedAlgebraicIff (growth : A.WeightBound p) (α : K₀) (v : Place K₀)
    (ne : α ≠ 0) (lt : mag v α < 1) :
    IsAlgebraic ℚ (scalarValue A α v) ↔ IsAlgebraic ℚ (scalarValue (trimmed A) α v) := by
  let P (i : I) := (supportedWeights A i).Infinite
  let z i := completedValue (input A.columns) α v i
  have parts : scalarValue (trimmed A) α v + ∑ i ∈ univ.filter (fun i => ¬ P i), z i =
      scalarValue A α v := by
    change (∑ i : Subtype P, z i.val) + _ = ∑ i, z i
    have e : ∑ i ∈ univ.filter P, z i = ∑ i : Subtype P, z i.val :=
      Finset.sum_subtype _ (by simp [P]) _
    rw [← e]
    exact Finset.sum_filter_add_sum_filter_not univ P z
  have fin : IsAlgebraic ℚ (∑ i ∈ univ.filter (fun i => ¬ P i), z i) := by
    apply isAlgebraic_iff_isIntegral.mpr
    apply IsIntegral.sum
    intro i hi
    exact (finiteColumnAlgebraic growth i (Set.not_infinite.mp (mem_filter.mp hi).2) α v ne lt).isIntegral
  rw [← parts]
  refine ⟨fun h => ?_,fun h => (h.isIntegral.add fin.isIntegral).isAlgebraic⟩
  have e := (h.isIntegral.sub fin.isIntegral).isAlgebraic
  simpa only [add_sub_cancel_right] using e

end Values
end
end I4Descenso.Scalar
