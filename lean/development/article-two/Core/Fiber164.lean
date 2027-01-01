import Core.Return162
namespace II164
theorem liftKernel {X Y : Type} [Zero X] [Zero Y] (f : X → X) (g : Y → Y) (p : X → Y)
    (p0 : p 0 = 0) (lift : ∀ x y, g y = p x → ∃ z, p z = y ∧ f z = x)
    (n : ℕ) (y : Y) (hy : g^[n] y = 0) : ∃ z, p z = y ∧ f^[n] z = 0 := by
  induction n generalizing y with
  | zero => exact ⟨0,p0.trans hy.symm,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hy
    obtain ⟨x,px,hx⟩ := ih _ hy
    obtain ⟨z,pz,hz⟩ := lift x y px.symm
    exact ⟨z,pz,by rw [Function.iterate_succ_apply,hz,hx]⟩

theorem triangular {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) {X : ι → Type}
    (F : (∀ i, X i) → (∀ i, X i))
    (dep : ∀ i (x y : ∀ j, X j), x i = y i → (∀ j, r j < r i → x j = y j) → F x i = F y i)
    (sur : ∀ i (x : ∀ j, X j), Function.Surjective (fun a : X i => F (Function.update x i a) i))
    (x y : ∀ i, X i) (cut : ℕ) (ok : ∀ i, r i < cut → F x i = y i) :
    ∃ z, (∀ i, r i < cut → z i = x i) ∧ F z = y := by
  have step (n : ℕ) : ∃ z, (∀ i, r i < cut → z i = x i) ∧
      ∀ i, r i < cut+n → F z i = y i := by
    induction n with
    | zero => exact ⟨x,fun _ _ => rfl,ok⟩
    | succ n ih =>
      obtain ⟨z,hx,hz⟩ := ih
      choose a ha using fun i => sur i z (y i)
      let w (i : ι) := if r i = cut+n then a i else z i
      have hw (i : ι) (h : r i < cut+n) : w i = z i := ite_eq_right h.ne
      refine ⟨w,fun i hi => (hw i (by omega)).trans (hx i hi),?_⟩
      intro i hi
      by_cases h : r i = cut+n
      · refine (dep i w (Function.update z i (a i)) ?_ ?_).trans (ha i)
        · simp [w,h]
        intro j hj
        have ne : j ≠ i := by rintro rfl; omega
        rw [hw j (by omega),Function.update_of_ne ne]
      exact (dep i w z (hw i (by omega)) (fun j hj => hw j (by omega))).trans (hz i (by omega))
  obtain ⟨z,hz,h⟩ := step (Finset.univ.sup r+1)
  refine ⟨z,hz,funext fun i => h i ?_⟩
  have le : r i ≤ Finset.univ.sup r := Finset.le_sup (f:=r) (Finset.mem_univ i)
  omega
end II164
