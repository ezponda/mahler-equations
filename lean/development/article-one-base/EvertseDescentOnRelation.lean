import EvertseDescentJoin

/-! A fixed exceptional relation reduces the bound to two smaller
coordinate sets. The constants are uniform on the full relation. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators Classical

theorem finiteRelationDescent {I : Type} [Fintype I] {S : Alphabet}
    (hs : PrimeSet S) {ε : ℝ} (ep : 0 < ε) {d : ℕ} (dp : 0 < d)
    (u : I → ℤ) (omitted : ∃ i, u i = 0)
    (smaller : ∀ A ⊂ (univ : Finset I), A.Nonempty →
      ∃ c : ℝ, 0 < c ∧ PartialEstimate S A (ε/2) c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Finset (SelectedPlace S)) (x : I → ℤ),
      NonvanishingSubsums univ x →
      (d : ℤ)*(∑ i, x i) = ∑ i, u i*x i →
      C * maximaProduct univ T x * (placeMaximum (none : SelectedPlace S) univ x)^(-ε) ≤
        coordinateProduct S univ x * totalProduct univ T x := by
  classical
  let support := (univ : Finset I).filter fun i => u i ≠ 0
  let Candidate := {A : Finset I // A ⊆ support ∧ A.Nonempty}
  let B (A : Candidate) := (univ : Finset I) \ A.val
  have Astrict (A : Candidate) : A.val ⊂ (univ : Finset I) := by
    obtain ⟨j,hj⟩ := omitted
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq => ?_⟩
    have mem : j ∈ A.val := eq ▸ mem_univ j
    exact (mem_filter.mp (A.property.1 mem)).2 hj
  have Bne (A : Candidate) : (B A).Nonempty := by
    change ((univ : Finset I) \ A.val).Nonempty
    rw [sdiff_nonempty]
    intro h
    obtain ⟨i,hi,ho⟩ := exists_of_ssubset (Astrict A)
    exact ho (h hi)
  have Bstrict (A : Candidate) : B A ⊂ (univ : Finset I) := by
    obtain ⟨i,hi⟩ := A.property.2
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq => ?_⟩
    exact (mem_sdiff.mp (eq ▸ (mem_univ i))).2 hi
  choose cA cpA PA using fun A : Candidate => smaller A.val (Astrict A) A.property.2
  choose cB cpB PB using fun A : Candidate => smaller (B A) (Bstrict A) (Bne A)
  have ehalf : 0 < ε/2 := by linarith
  choose ca caPos estA using fun (A : Candidate) (T : Finset (SelectedPlace S)) =>
    weightedDescentEstimate hs (subset_univ A.val) A.property.2 u
      (fun i hi => (mem_filter.mp (A.property.1 hi)).2) dp ehalf (cpA A) (PA A) T
  choose cb cbPos estB using fun (A : Candidate) (V : Finset (SelectedPlace S)) =>
    complementDescentEstimate hs univ A.val (subset_univ _) A.property.2 (B A) rfl
      (Bne A) u dp ehalf (cpB A) (PB A) V
  obtain ⟨C₁,C₁p,C₁le⟩ := finitePositiveMinimum
    (fun p : Candidate × Finset (SelectedPlace S) => ca p.1 p.2)
    (fun p => caPos p.1 p.2)
  obtain ⟨C₂,C₂p,C₂le⟩ := finitePositiveMinimum
    (fun p : Candidate × Finset (SelectedPlace S) => cb p.1 p.2)
    (fun p => cbPos p.1 p.2)
  refine ⟨C₁*C₂,mul_pos C₁p C₂p,?_⟩
  intro T x xn relation
  let y (i : I) := u i*x i
  have supportSum : (∑ i ∈ support, y i) = ∑ i, y i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have eq : u i = 0 := by simpa [support] using hi
    simp [y,eq]
  obtain ⟨j,_⟩ := omitted
  have hU : (univ : Finset I).Nonempty := ⟨j,mem_univ _⟩
  have weightedNZ : ∑ i ∈ support, y i ≠ 0 := by
    rw [supportSum,show (∑ i, y i) = ∑ i, u i*x i from rfl,← relation]
    exact mul_ne_zero (by exact_mod_cast dp.ne') (xn _ subset_rfl hU)
  obtain ⟨J,hJ,hne,total,mmin⟩ := trimZeroSubsums y support weightedNZ
  let A : Candidate := ⟨J,hJ,hne⟩
  have sumEq : (∑ i ∈ A.val, u i*x i) = (d : ℤ)*(∑ i, x i) :=
    total.trans (supportSum.trans relation.symm)
  have az : NonvanishingSubsums A.val (fun i => u i*x i) := mmin
  choose chief _ maxAt using fun v : SelectedPlace S => placeMaximum_attained v hU x
  let V := T.filter fun v => chief v ∈ B A
  have Vsub : V ⊆ T := filter_subset _ _
  have whichA (v : SelectedPlace S) (hv : v ∈ T \ V) :
      placeMaximum v A.val x = placeMaximum v univ x := by
    have active : chief v ∈ A.val := by
      by_contra no
      have inB : chief v ∈ B A := mem_sdiff.mpr ⟨mem_univ _,no⟩
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,inB⟩)
    exact le_antisymm
      (placeMaximum_le v x (by unfold placeMaximum; positivity)
        (fun i _ => placeMaximum_spec v x (mem_univ i)))
      (by rw [maxAt v]; exact placeMaximum_spec v x active)
  have whichB (v : SelectedPlace S) (hv : v ∈ V) :
      placeMaximum v (B A) x = placeMaximum v univ x := by
    exact le_antisymm
      (placeMaximum_le v x (by unfold placeMaximum; positivity)
        (fun i _ => placeMaximum_spec v x (mem_univ i)))
      (by rw [maxAt v]; exact placeMaximum_spec v x (mem_filter.mp hv).2)
  have wp := estA A T x xn az sumEq
  have bp := estB A V x xn sumEq
  have goAch : (C₁ : ℝ) ≤ ca A T := C₁le (A,T)
  have goBch : (C₂ : ℝ) ≤ cb A V := C₂le (A,V)
  have MA : 0 ≤ maximaProduct A.val T x := prod_nonneg fun v _ => by unfold placeMaximum; positivity
  have MB : 0 ≤ maximaProduct (B A) V x := prod_nonneg fun v _ => by unfold placeMaximum; positivity
  have HP : 0 ≤ placeMaximum (none : SelectedPlace S) univ x := by unfold placeMaximum; positivity
  refine joinDescentEstimates hs (subset_univ _) hne rfl Vsub x xn ε C₁ C₂ C₂p whichA whichB ?_ ?_
  · simpa only [neg_div] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right goAch MA)
        (Real.rpow_nonneg HP _)).trans wp
  · simpa only [neg_div] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right goBch MB)
        (Real.rpow_nonneg HP _)).trans bp

end ArticleI.Manuscript
