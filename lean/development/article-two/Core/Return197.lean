import Core.Total197
noncomputable section
namespace II197
open II105 Finset Filter Cardinal LinearMap
open scoped Classical
variable {K E I : Type} [Field K] [Field E] [Algebra K E]

theorem total (s : ℕ → I → AffineRow K I) (v : ℕ → I → E)
    (step : ∀ h i, v h i = rowValue (s h i) (v (h+1)))
    (deep : ∀ᶠ h in atTop, AlgebraicIndependent K (v h))
    (loss : ℕ → ℕ) (L : ℕ) (cost : ∀ h, ∑ i ∈ range h, loss i ≤ L)
    (localBound : ∀ h, Module.rank K (ker (mat (s h))) ≤ loss h) :
    ∃ S : Set I, #(↥(Sᶜ : Set I)) ≤ L ∧ AlgebraicIndependent K (fun i : S => v 0 i.val) := by
  obtain ⟨H,ind⟩ := deep.exists
  let R (h : ℕ) := fun i => advance s 0 i h
  have bound (h : ℕ) : Module.rank K (ker (mat (R h))) ≤ ((∑ i ∈ range h, loss i : ℕ) : Cardinal) := by
    induction h with
    | zero =>
      have E : mat (R 0) = LinearMap.id := by
        apply Finsupp.lhom_ext'
        intro i
        ext a
        simp [mat,R,advance,coordinate,Finsupp.linearCombination_apply,Finsupp.sum]
      simp [E]
    | succ h ih =>
      rw [sum_range_succ,add_comm _ (loss h),Nat.cast_add,show mat (R (h+1)) = _ from product s h]
      exact (defect_comp _ _).trans (add_le_add (localBound h) ih)
  obtain ⟨S,li,card⟩ := remove (K:=K) (fun i => (R H i).2)
  refine ⟨S,card.trans ((bound H).trans (by exact_mod_cast cost H)),?_⟩
  have ha := affine (fun i : S => R H i.val) li (v H) ind
  have e (i : S) : rowValue (R H i.val) (v H) = v 0 i.val := by
    simpa [R] using advanceValue s v step 0 i.val H
  simpa only [e] using ha

theorem finiteLoss (v : I → E) (S : Set I) (L : ℕ) (card : #(↥(Sᶜ : Set I)) ≤ L)
    (ind : AlgebraicIndependent K (fun i : S => v i.val)) {n : ℕ} (u : Fin n ↪ I) :
    (n : Cardinal) ≤ Algebra.trdeg K (IntermediateField.adjoin K (Set.range (v ∘ u))) + L := by
  let T := {a : Fin n | u a ∈ S}
  let A := IntermediateField.adjoin K (Set.range (v ∘ u))
  let x (i : T) : A := ⟨v (u i.val),IntermediateField.subset_adjoin K _ ⟨i.val,rfl⟩⟩
  have ai : AlgebraicIndependent K x := by
    apply AlgebraicIndependent.of_comp A.val
    exact ind.comp (fun i : T => ⟨u i.val,i.property⟩)
      (fun a b e => Subtype.ext (u.injective (congrArg Subtype.val e)))
  let e : (↥(Tᶜ : Set (Fin n))) ↪ ↥(Sᶜ : Set I) :=
    ⟨fun i => ⟨u i.val,i.property⟩,fun a b h => Subtype.ext (u.injective (congrArg Subtype.val h))⟩
  have b := add_le_add ai.cardinalMk_le_trdeg ((Cardinal.mk_le_of_injective e.injective).trans card)
  have E := Cardinal.mk_congr (Equiv.sumCompl (fun i : Fin n => i ∈ T))
  simp only [Cardinal.mk_sum,Cardinal.mk_fin,Cardinal.lift_id] at E
  exact E.ge.trans b
end II197
