import Core.One162

namespace II162
theorem filtered {A E ι : Type} [CommRing A] [Field E] [Fintype ι]
    (S : Subring A) (x : ι → A) (weight : ι → ℕ) (τ : A →+* A) (f g : A →+* E)
    (gen : ∀ a, a ∈ S ⊔ Subring.closure (Set.range x))
    (stable : ∀ a ∈ S, τ a ∈ S)
    (prev : ∀ a ∈ S, f a = 0 → g a = 0)
    (source : ∀ a, f a = 0 → f (τ a) = 0)
    (dest : ∀ a, g (τ a) = 0 ↔ f a = 0)
    (aff : ∀ i, ∃ u v, u ∈ S ∧ g u ≠ 0 ∧ v ∈ S ⊔ Subring.closure (x '' {k | weight k < weight i}) ∧
      τ (x i) = u*x i+v) : ∀ a, f a = 0 → g a = 0 := by
  classical
  let R (s : Finset ι) := S ⊔ Subring.closure (x '' (s : Set ι))
  let down (s : Finset ι) := ∀ i ∈ s, ∀ k, weight k < weight i → k ∈ s
  have sm (s : Finset ι) : S ≤ R s := le_sup_left
  have lower (s : Finset ι) (i : ι) (hi : ∀ k, weight k < weight i → k ∈ s) :
      S ⊔ Subring.closure (x '' {k | weight k < weight i}) ≤ R s :=
    sup_le_sup_left (Subring.closure_mono (Set.image_mono (fun k hk => hi k hk))) _
  have fixed (s : Finset ι) (hs : down s) : ∀ a ∈ R s, τ a ∈ R s := by
    change R s ≤ (R s).comap τ
    refine sup_le (fun a ha => sm s (stable a ha)) (Subring.closure_le.mpr ?_)
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨u,v,hu,_,hv,e⟩ := aff i
    change τ (x i) ∈ R s
    rw [e]
    exact (R s).add_mem ((R s).mul_mem (sm s hu)
      ((show Subring.closure (x '' (s : Set ι)) ≤ R s from le_sup_right)
        (Subring.subset_closure ⟨i,hi,rfl⟩))) (lower s i (hs i hi) hv)
  have step (s : Finset ι) (hs : down s) : ∀ a ∈ R s, f a = 0 → g a = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | ne
      · simpa [R] using prev
      obtain ⟨i,hi,top⟩ := Finset.exists_max_image s weight ne
      have sub (j) (hj : j ∈ s) (k) (hk : weight k < weight j) : k ∈ s.erase i :=
        Finset.mem_erase.mpr ⟨ne_of_apply_ne weight (hk.trans_le (top j hj)).ne,hs j hj k hk⟩
      have he : down (s.erase i) := fun j hj => sub j (Finset.mem_of_mem_erase hj)
      obtain ⟨u,v,hu,unit,hv,e⟩ := aff i
      have H := extendOne (R (s.erase i)) τ (fixed _ he) (x i) u v (sm _ hu)
        (lower _ i (sub i hi) hv) e f g unit (ih _ (Finset.erase_ssubset hi) he) source dest
      have le : R s ≤ R (s.erase i) ⊔ Subring.closure {x i} := by
        refine sup_le ((sm _).trans le_sup_left) (Subring.closure_le.mpr ?_)
        rintro _ ⟨j,hj,rfl⟩
        by_cases eq : j = i
        · subst j
          exact (show Subring.closure {x i} ≤ R (s.erase i) ⊔ Subring.closure {x i} from
            le_sup_right) (Subring.subset_closure rfl)
        exact (show Subring.closure (x '' (↑(s.erase i) : Set ι)) ≤ R (s.erase i) ⊔ Subring.closure {x i}
          from le_sup_right.trans le_sup_left) (Subring.subset_closure ⟨j,Finset.mem_erase.mpr ⟨eq,hj⟩,rfl⟩)
      exact fun a ha => H a (le ha)
  exact fun a => step Finset.univ (fun _ _ k _ => Finset.mem_univ k) a (by simpa [R] using gen a)

end II162
