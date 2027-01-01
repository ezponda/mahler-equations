import Core.Apps187
import Core.Tower162

namespace II189

/-- Translation of the locus in coordinate-ring form. S is the scalar subring,
x the derivative coordinates and τ the untwisted pullback. -/
theorem lemma311 {A E ι K : Type} [CommRing A] [Field E] [Fintype ι] [AddCommGroup K]
    (S : Subring A) (x : ι → A) (weight : ι → ℕ) (τ : A →+* A) (f : A →+* E)
    (gen : ∀ a, a ∈ S ⊔ Subring.closure (Set.range x))
    (stable : ∀ a ∈ S, τ a ∈ S)
    (aff : ∀ i, ∃ u v, u ∈ S ∧ IsUnit u ∧ v ∈ S ⊔ Subring.closure (x '' {k | weight k < weight i}) ∧
      τ (x i) = u*x i+v)
    (sol : ∀ a, f (τ a) = 0 ↔ f a = 0)
    (step : K →+ K) (T : K → A →+* A)
    (zero : ∀ a, T 0 a = a) (add : ∀ k j a, T (k+j) a = T k (T j a))
    (cov : ∀ k a, T k (τ a) = τ (T (step k) a))
    (generic : ∀ a ∈ S, f a = 0 → a = 0)
    (r : ℕ) (k : K) (hk : step^[r] k = 0) :
    ∀ a, f (T k a) = 0 ↔ f a = 0 := by
  induction r generalizing k with
  | zero =>
    change k = 0 at hk
    simp [hk,zero]
  | succ r ih =>
    have forward (j : K) (hj : step^[r+1] j = 0) :
        ∀ a, f a = 0 → f (T j a) = 0 := by
      rw [Function.iterate_succ_apply] at hj
      refine II162.filtered S x weight τ f (f.comp (T j)) gen stable ?_
        (fun a => (sol a).mpr) ?_ ?_
      · intro a ha h
        rw [generic a ha h,map_zero]
      · intro a
        rw [RingHom.comp_apply,cov,sol,ih _ hj]
      · intro i
        obtain ⟨u,v,hu,unit,hv,eq⟩ := aff i
        exact ⟨u,v,hu,(unit.map (f.comp (T j))).ne_zero,hv,eq⟩
    have neg (n : ℕ) (j : K) : step^[n] (-j) = -step^[n] j := by
      induction n with
      | zero => rfl
      | succ n h => rw [Function.iterate_succ_apply',h,map_neg,Function.iterate_succ_apply']
    intro a
    refine ⟨fun h => ?_,forward k hk a⟩
    have H := forward (-k) (by rw [neg,hk,neg_zero]) _ h
    rwa [← add,neg_add_cancel,zero] at H

/-- Every geometric point satisfying the equations of the locus stays
on it. The coefficient field and the point field need not agree. -/
theorem locus {A E B K : Type} [CommRing A] [Field E] [CommRing B] [AddCommGroup K]
    (f : A →+* E) (T : K → A →+* A)
    (zero : ∀ a, T 0 a = a) (add : ∀ k j a, T (k+j) a = T k (T j a))
    (k : K) (h : ∀ a, f (T k a) = 0 ↔ f a = 0) (y : A →+* B) :
    (RingHom.ker f ≤ RingHom.ker (y.comp (T k))) ↔
      RingHom.ker f ≤ RingHom.ker y := by
  constructor
  · intro sub a ha
    change f a = 0 at ha
    have H := (h (T (-k) a)).mp (by rwa [← add,add_neg_cancel,zero])
    have e : y (T k (T (-k) a)) = 0 := sub (show T (-k) a ∈ RingHom.ker f from H)
    rwa [← add,add_neg_cancel,zero] at e
  · intro sub a ha
    exact sub (show T k a ∈ RingHom.ker f from (h a).mpr ha)

end II189
