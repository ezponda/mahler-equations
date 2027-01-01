import EvertseDescentPlaces

/-! The subspace cover used at each stage of the nonzero-subsum descent. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators Classical

/-- Replace one coordinate by the sum of all coordinates. This is an
invertible system of linear forms regardless of the index removed. -/
noncomputable def replaceWithSum {I : Type} [Fintype I] (a : I) :
    (I → ℚ) ≃ₗ[ℚ] (I → ℚ) where
  toFun x i := if i = a then ∑ j, x j else x i
  invFun y i := if i = a then y a - ∑ j ∈ univ.erase a, y j else y i
  left_inv x := by
    funext i
    by_cases e : i = a
    · subst i
      simp only [ite_true]
      have hsum : (∑ j ∈ (univ : Finset I).erase a, if j = a then ∑ k, x k else x j) =
          ∑ j ∈ (univ : Finset I).erase a, x j :=
        sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
      rw [hsum,← sum_erase_add univ x (mem_univ a),add_sub_cancel_left]
    · simp [e]
  right_inv y := by
    funext i
    by_cases e : i = a
    · subst i
      simp only [ite_true]
      rw [← sum_erase_add univ (fun j => if j = a then y a - ∑ k ∈ univ.erase a, y k else y j)
        (mem_univ a)]
      have hsum : (∑ j ∈ (univ : Finset I).erase a,
          if j = a then y a - ∑ k ∈ univ.erase a, y k else y j) =
          ∑ j ∈ (univ : Finset I).erase a, y j :=
        sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
      rw [hsum]
      simp only [ite_true]
      ring
    · simp [e]
  map_add' x y := by
    funext i
    by_cases e : i = a <;> simp [e,sum_add_distrib]
  map_smul' c x := by
    funext i
    by_cases e : i = a <;> simp [e,smul_eq_mul,mul_sum]

/-- At the places of T use the sum in the specified coordinate.
At other places keep every coordinate. -/
noncomputable def descentForms {I : Type} [Fintype I] {S : Alphabet}
    (T : Finset (SelectedPlace S)) (a : SelectedPlace S → I) (v : SelectedPlace S) :
    (I → ℚ) ≃ₗ[ℚ] (I → ℚ) :=
  if v ∈ T then replaceWithSum (a v) else LinearEquiv.refl ℚ _

private theorem localDescentProduct {n : ℕ} {S : Alphabet}
    (T : Finset (SelectedPlace S)) (a : SelectedPlace S → Fin n) (x : Fin n → ℤ)
    (chosen : ∀ v ∈ T, placeMaximum v univ x = placeValue v (x (a v) : ℚ))
    (v : SelectedPlace S) :
    (∏ i, placeValue v (descentForms T a v (fun j => (x j : ℚ)) i)) *
        (if v ∈ T then placeMaximum v univ x else 1) =
      (∏ i, placeValue v (x i : ℚ)) *
        (if v ∈ T then placeValue v ((∑ j, x j : ℤ) : ℚ) else 1) := by
  by_cases hv : v ∈ T
  · simp only [descentForms,if_pos hv,chosen v hv]
    let k := a v
    rw [← prod_erase_mul univ (fun i => placeValue v (replaceWithSum k
       (fun j => (x j : ℚ)) i)) (mem_univ k),
      ← prod_erase_mul univ (fun i => placeValue v (x i : ℚ)) (mem_univ k)]
    have eq : (∏ i ∈ (univ : Finset (Fin n)).erase k,
        placeValue v (replaceWithSum k (fun j => (x j : ℚ)) i)) =
        ∏ i ∈ (univ : Finset (Fin n)).erase k, placeValue v (x i : ℚ) := by
      exact prod_congr rfl fun i hi => by
        simp [replaceWithSum, (mem_erase.mp hi).1]
    rw [eq]
    have atK : replaceWithSum k (fun j => (x j : ℚ)) k = ((∑ j, x j : ℤ) : ℚ) := by
      simp [replaceWithSum]
    rw [atK]
    exact mul_right_comm _ _ _
  · simp [descentForms,hv]

theorem descentForms_product {n : ℕ} (S : Alphabet)
    (T : Finset (SelectedPlace S)) (a : SelectedPlace S → Fin n) (x : Fin n → ℤ)
    (chosen : ∀ v ∈ T, placeMaximum v univ x = placeValue v (x (a v) : ℚ)) :
    rationalFormsProduct S (descentForms T a none) (fun p => descentForms T a (some p)) x *
        maximaProduct univ T x =
      coordinateProduct S univ x * totalProduct univ T x := by
  have forms : rationalFormsProduct S (descentForms T a none) (fun p => descentForms T a (some p)) x =
      ∏ v : SelectedPlace S, ∏ i, placeValue v (descentForms T a v (fun j => (x j : ℚ)) i) := by
    rw [Fintype.prod_option]
    rfl
  have maxEq : maximaProduct univ T x =
      ∏ v : SelectedPlace S, if v ∈ T then placeMaximum v univ x else 1 := by
    rw [maximaProduct,← prod_filter]
    simp
  have totalEq : totalProduct univ T x =
      ∏ v : SelectedPlace S, if v ∈ T then placeValue v ((∑ j, x j : ℤ) : ℚ) else 1 := by
    rw [totalProduct,← prod_filter]
    simp
  have coord : coordinateProduct S univ x =
      ∏ v : SelectedPlace S, ∏ i, placeValue v (x i : ℚ) := Finset.prod_comm
  rw [forms,maxEq,totalEq,coord,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun v _ => localDescentProduct T a x chosen v

/-- All tuples that beat the unit-constant lower estimate lie in a
finite union of proper rational subspaces. The union is independent
of both the tuple and the subset of places. -/
theorem descentBadTuplesCover (subspace : RationalPadicSubspaceTheorem)
    {n : ℕ} (hn : 2 ≤ n) (S : Alphabet) (hs : PrimeSet S) (ε : ℝ) (ep : 0 < ε) :
    ∃ (W : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ U ∈ W, U ≠ ⊤) ∧
      ∀ (T : Finset (SelectedPlace S)) (x : Fin n → ℤ), (∀ i, x i ≠ 0) →
        coordinateProduct S univ x * totalProduct univ T x <
          maximaProduct univ T x * (minimalTupleHeight x : ℝ)^(-ε) →
        ∃ U ∈ W, (fun i => (x i : ℚ)) ∈ U := by
  classical
  let Profile := Finset (SelectedPlace S) × (SelectedPlace S → Fin n)
  choose W proper cover using fun p : Profile => subspace n hn S hs
    (descentForms p.1 p.2 none) (fun v => descentForms p.1 p.2 (some v)) ε ep
  refine ⟨univ.biUnion W,?_,?_⟩
  · intro U hU
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hU
    exact proper p U hp
  · intro T x nz small
    let j : Fin n := ⟨0,by omega⟩
    have nonempty : (univ : Finset (Fin n)).Nonempty := ⟨j,mem_univ _⟩
    have xnz : x ≠ 0 := fun h => nz j (congrFun h j)
    choose a _ chosen using fun v : SelectedPlace S => placeMaximum_attained v nonempty x
    have maxPos : 0 < maximaProduct univ T x :=
      prod_pos (fun v _ => placeMaximum_pos hs v nonempty x (fun i _ => nz i))
    have inequality : rationalFormsProduct S (descentForms T a none)
        (fun v => descentForms T a (some v)) x < (minimalTupleHeight x : ℝ)^(-ε) := by
      rw [← descentForms_product S T a x (fun v _ => chosen v)] at small
      exact lt_of_mul_lt_mul_right (by simpa only [mul_comm] using small) maxPos.le
    obtain ⟨U,hU,inside⟩ := cover (T,a) x xnz inequality
    exact ⟨U,mem_biUnion.mpr ⟨(T,a),mem_univ _,hU⟩,inside⟩

end ArticleI.Manuscript
