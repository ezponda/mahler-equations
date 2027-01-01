import Core.Return166

namespace II168
open MvPolynomial
variable {G : Type} [AddCommGroup G] {I K : Type} [Field K]

private theorem finiteCover (π : G →+ (I → K)) (A : ℕ → AddSubgroup G) (inc : Monotone A)
    (H : AddSubgroup G) (d : ℕ) (bound : ∀ n (x : Fin (d+1) → G), (∀ i, x i ∈ A n) →
      ∃ i j, i ≠ j ∧ π (x i - x j) ∈ H.map π) :
    ∃ S : Finset G, ∀ n, ∀ x ∈ A n, ∃ y ∈ S, π (x-y) ∈ H.map π := by
  classical
  by_contra! h
  have large (k : ℕ) : ∃ (n : ℕ) (x : Fin k → G), (∀ i, x i ∈ A n) ∧
      ∀ i j, i ≠ j → π (x i - x j) ∉ H.map π := by
    induction k with
    | zero => exact ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨n,x,hx,sep⟩ := ih
      obtain ⟨m,y,hy,out⟩ := h (Finset.univ.image x)
      have diff (i : Fin k) := out (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
      refine ⟨max n m,Fin.cons y x,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact inc (le_max_right _ _) hy
        | succ i => exact inc (le_max_left _ _) (hx i)
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact fun h => (h rfl).elim
        · exact fun _ => diff _
        · rename_i i
          intro _ e
          apply diff i
          simpa only [← map_neg,neg_sub,Fin.cons_zero,Fin.cons_succ] using (H.map π).neg_mem e
        · exact fun ne => sep _ _ (fun eq => ne (congrArg Fin.succ eq))
  obtain ⟨n,x,hx,sep⟩ := large (d+1)
  obtain ⟨i,j,ne,e⟩ := bound n x hx
  exact sep i j ne e

theorem cover [Infinite K] (π : G →+ (I → K)) (A : ℕ → AddSubgroup G) (inc : Monotone A)
    (H : AddSubgroup G) (d : ℕ)
    (bound : ∀ n (x : Fin (d+1) → G), (∀ i, x i ∈ A n) →
      ∃ i j, i ≠ j ∧ π (x i - x j) ∈ H.map π)
    (dense : ∀ P : MvPolynomial I K, (∀ n, ∀ x ∈ A n, MvPolynomial.eval (π x) P = 0) → P = 0) :
    ∀ P : MvPolynomial I K, (∀ x ∈ H, MvPolynomial.eval (π x) P = 0) → P = 0 := by
  classical
  obtain ⟨S,hS⟩ := finiteCover π A inc H d bound
  intro P van
  let Q (y : G) := bind₁ (fun i => X i - C (π y i)) P
  have ev (y : G) (x : I → K) : eval x (Q y) = eval (x - π y) P := by
    change eval₂Hom (RingHom.id K) x (bind₁ _ P) = _
    rw [eval₂Hom_bind₁]
    congr 2
    funext i
    simp
  have prod : ∏ y ∈ S, Q y = 0 := by
    apply dense
    intro n x hx
    obtain ⟨y,hy,z,hz,e⟩ := hS n x hx
    rw [map_prod]
    refine Finset.prod_eq_zero hy ?_
    rw [ev,← map_sub,← e]
    exact van z hz
  obtain ⟨y,_,eq⟩ := Finset.prod_eq_zero_iff.mp prod
  apply MvPolynomial.funext
  intro x
  have E := ev y (x + π y)
  rw [eq,map_zero,add_sub_cancel_right] at E
  exact E.symm.trans (map_zero _).symm

end II168
