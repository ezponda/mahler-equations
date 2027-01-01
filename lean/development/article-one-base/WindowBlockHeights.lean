import MinimalSumHeight

/-! Simultaneous height bounds for the minimal blocks of an arbitrary
labelled coefficient equality. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

/-- The arithmetic finiteness input is needed only for lengths up to
`M`. One height threshold then works for all nonempty minimal blocks,
including blocks on different label types. -/
theorem windowUniformBlockRatios (S : Finset ℕ) (M : ℕ)
    (finiteness : ∀ n : ℕ, n ≤ M → PrimitiveBandFiniteness S (Fin n))
    (γ ε : ℝ) (positive : 0 < γ) (slack : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type} (y : I → ℤ) (T : Finset I),
      T.card ≤ M → (∀ i ∈ T, y i ≠ 0) → MinimalZeroBlock y T →
      ((∏ i ∈ T, outsideBandMass S (y i).natAbs : ℕ) : ℝ) ≤ L^γ →
      ∀ i ∈ T, ∀ j ∈ T, (bandRatioHeight (y i) (y j) : ℝ) ≤ L^(γ+ε) := by
  have atLength (n : Fin (M+1)) : ∀ᶠ L : ℝ in atTop, ∀ y : Fin n.val → ℤ,
      (∀ i, y i ≠ 0) → MinimalZeroBlock y univ →
      ((∏ i, outsideBandMass S (y i).natAbs : ℕ) : ℝ) ≤ L^γ →
      ∀ i j, (bandRatioHeight (y i) (y j) : ℝ) ≤ L^(γ+ε) := by
    by_cases hn : 0 < n.val
    · let _ : Nonempty (Fin n.val) := ⟨⟨0,hn⟩⟩
      exact minimalIntegerSumRatios S (finiteness n.val (by omega)) γ ε positive slack
    · exact Eventually.of_forall (fun _ _ _ _ _ i _ => (hn (Nat.zero_lt_of_lt i.isLt)).elim)
  filter_upwards [eventually_all.mpr atLength] with L threshold
  intro I y T card nonzero minimal cost i hi j hj
  let n : Fin (M+1) := ⟨T.card,by omega⟩
  let e : Fin n.val ≃ T := (equivFinOfCardEq (rfl : T.card = T.card)).symm
  let f : Fin n.val ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  let z : Fin n.val → ℤ := y ∘ f
  have full : (univ : Finset (Fin n.val)).map f = T := by
    ext k
    constructor
    · rintro hk
      obtain ⟨a,_,rfl⟩ := mem_map.mp hk
      exact (e a).property
    · intro hk
      obtain ⟨a,ha⟩ := e.surjective ⟨k,hk⟩
      exact mem_map.mpr ⟨a,mem_univ _,congrArg Subtype.val ha⟩
  have sub (U : Finset (Fin n.val)) (hu : U ⊂ univ) : U.map f ⊂ T := by
    rw [← full]
    exact map_ssubset_map.mpr hu
  have mn : MinimalZeroBlock z univ := by
    refine ⟨?_,?_,?_⟩
    · exact (Finset.map_nonempty).mp (full.symm ▸ minimal.1)
    · simpa only [← full,sum_map,z,Function.comp_apply] using minimal.2.1
    · intro U hu hne
      exact fun he => minimal.2.2 _ (sub U hu) (hne.map (f := f)) (by simpa only [sum_map,z,Function.comp_apply] using he)
  have ez := threshold n z (fun a => nonzero _ (e a).property) mn
    (by simpa only [← full,prod_map,z,Function.comp_apply] using cost)
  have fi : f (e.symm ⟨i,hi⟩) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
  have fj : f (e.symm ⟨j,hj⟩) = j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)
  simpa only [z,Function.comp_apply,fi,fj] using ez (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)

/-- A common height bound excludes every forbidden occurrence from its
target block, then the labelled matching uses the top mixed degree. -/
theorem matchWindowTargetsByHeight {I : Type} [DecidableEq I]
    (y : I → ℤ) (S targets mixed shifts : Finset I) (H : ℝ)
    (zero : (∑ i ∈ S, y i) = 0) (targetSubset : targets ⊆ S) (degree : mixed.card ≤ targets.card)
    (height : ∀ T ⊆ S, MinimalZeroBlock y T → ∀ i ∈ T, ∀ j ∈ T,
      (bandRatioHeight (y i) (y j) : ℝ) ≤ H)
    (excluded : ∀ i ∈ targets, ∀ j ∈ S, j ≠ i → j ∉ mixed → j ∉ shifts →
      H < (bandRatioHeight (y i) (y j) : ℝ))
    (targetSeparation : ∀ i ∈ targets, ∀ j ∈ targets, i ≠ j →
      H < (bandRatioHeight (y i) (y j) : ℝ))
    (shiftOnly : ∀ i ∈ targets, ∀ U ⊆ shifts, i ∉ U → (∑ j ∈ U, y j) ≠ -y i) :
    ∃ B : Finset (Finset I), (∀ T ∈ B, MinimalZeroBlock y T) ∧ B.biUnion id = S ∧
      (B : Set (Finset I)).PairwiseDisjoint id ∧
      ∃ e : targets ≃ mixed, ∀ u : targets, ∃ T ∈ B,
        u.val ∈ T ∧ (e u).val ∈ T ∧ ∀ v : mixed, v.val ∈ T → v = e u := by
  apply matchTargetBlocks y S targets mixed zero targetSubset degree
  · intro T ht minimal i hi j hj ti tj
    by_contra ne
    exact (targetSeparation i hi j hj ne).not_ge (height T ht minimal i ti j tj)
  · intro T ht minimal i hi ti
    by_contra no
    push Not at no
    have onlyShifts : T.erase i ⊆ shifts := by
      intro j hj
      have ⟨ji,tj⟩ := mem_erase.mp hj
      by_contra hs
      exact (excluded i hi j (ht tj) ji (fun m => no j m tj) hs).not_ge
        (height T ht minimal i ti j tj)
    have shiftSum := sum_erase_add T y ti
    rw [minimal.2.1,add_eq_zero_iff_eq_neg] at shiftSum
    exact shiftOnly i hi (T.erase i) onlyShifts (notMem_erase i T) shiftSum

end ArticleI.Manuscript
