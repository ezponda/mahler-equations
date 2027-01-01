import Core.Rank263
noncomputable section
namespace II264
open Algebra Set
variable {K E : Type} [Field K] [Field E] [Algebra K E]
theorem propagate (x : ℕ → E) (σ : E →+* E)
    (base : ∀ a : K, σ (algebraMap K E a) ∈ Set.range (algebraMap K E))
    (step : ∀ n, σ (x n) = x (n+1)) (n : ℕ)
    (h : IsAlgebraic (adjoin K (x '' Iio n)) (x n)) :
    IsAlgebraic (adjoin K (x '' Iio (n+1))) (x (n+1)) := by
  let A := adjoin K (x '' Iio n)
  let B := adjoin K (x '' Iio (n+1))
  have mem (a : E) (ha : a ∈ A) : σ a ∈ B := by
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i,hi,rfl⟩ := hy
      rw [step]
      exact subset_adjoin ⟨i+1,Nat.succ_lt_succ hi,rfl⟩
    | algebraMap a =>
      obtain ⟨b,hb⟩ := base a
      rw [← hb]
      exact B.algebraMap_mem b
    | add a b _ _ ha hb => rw [map_add]; exact B.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact B.mul_mem ha hb
  let f := (σ.comp A.val.toRingHom).codRestrict B (fun a => mem a a.property)
  rw [← step]
  exact h.ringHom_of_comp_eq f σ (fun _ _ e => Subtype.ext (σ.injective
    (congrArg (fun z : B => z.val) e))) rfl

theorem orbit (x : ℕ → E) (σ : E →+* E)
    (base : ∀ a : K, σ (algebraMap K E a) ∈ Set.range (algebraMap K E))
    (step : ∀ n, σ (x n) = x (n+1))
    (u : ℕ → ℕ) (ind : AlgebraicIndependent K (x ∘ u)) : AlgebraicIndependent K x := by
  classical
  have initial (n : ℕ) : AlgebraicIndepOn K x (Iio n) := by
    induction n with
    | zero => exact algebraicIndependent_empty_type
    | succ n ih =>
      rw [show Iio (n+1) = insert n (Iio n) by ext; simp,
        AlgebraicIndepOn.insert_iff (by simp)]
      refine ⟨ih,fun alg => ?_⟩
      let S := x '' Iio n
      have all (r : ℕ) (hr : n ≤ r) : IsAlgebraic (adjoin K (x '' Iio r)) (x r) := by
        induction hr with
        | refl => exact alg
        | step _ ih => exact propagate x σ base step _ ih
      have dep (r : ℕ) : IsAlgebraic (adjoin K S) (x r) := by
        induction r using Nat.strong_induction_on with
        | h r ih =>
          by_cases h : r < n
          · exact isAlgebraic_algebraMap (⟨x r,subset_adjoin ⟨r,h,rfl⟩⟩ : adjoin K S)
          apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ (all r (le_of_not_gt h))
          rintro _ ⟨⟨m,hm,rfl⟩,_⟩
          exact ih m hm
      have bas : (AlgebraicIndependent.matroid K E).IsBasis S (Set.range x) := by
        rw [AlgebraicIndependent.matroid_isBasis_iff]
        refine ⟨?_,image_subset_range _ _,?_⟩
        · have p : AlgebraicIndependent K (fun r : Iio n => x r) := ih
          apply p.to_subtype_range' (t:=S)
          ext y
          simp [S]
        · rintro _ ⟨r,rfl⟩; exact dep r
      have ai : (AlgebraicIndependent.matroid K E).Indep (Set.range (x ∘ u)) :=
        ind.to_subtype_range
      have le := ai.cardinalMk_le_isBasis bas (range_comp_subset_range _ _)
      have fin : S.Finite := (finite_Iio n).image x
      exact (Set.infinite_range_of_injective ind.injective)
        (Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp
          (lt_of_le_of_lt le (Cardinal.lt_aleph0_iff_finite.mpr fin.to_subtype))))
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨b,hb⟩ := ht.bddAbove
  exact (initial (b+1)).mono (fun a ha => Nat.lt_succ_of_le (hb ha))
end II264
