import Core.Return197
noncomputable section
namespace II197
open Finset II105
open scoped Classical
variable {K I : Type} [Field K]

theorem budget (P : Polynomial K) (x : ℕ → I → K)
    (inj : Function.Injective (fun a : ℕ × I => x a.1 a.2))
    (S : ℕ → Finset I) (h : ℕ) :
    (∑ i ∈ range h, ∑ n ∈ S i, P.rootMultiplicity (x i n)) ≤ P.natDegree := by
  let f (z : Σ _ : ℕ, I) := x z.1 z.2
  have fi : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have H : (i,a) = (j,b) := inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj H
    rfl
  let U := (range h).sigma S
  let T := U.image f
  calc
    _ = ∑ z ∈ U, P.roots.count (f z) := by
      simp only [U,f,Finset.sum_sigma,Polynomial.count_roots]
    _ = ∑ a ∈ T, P.roots.count a := by unfold T; rw [Finset.sum_image fi.injOn]
    _ ≤ ∑ a ∈ T ∪ P.roots.toFinset, P.roots.count a :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _ = P.roots.card := Multiset.sum_count_eq_card (fun a ha =>
       mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := P.card_roots'

theorem pivotCost (R : I × ℕ → AffineRow K (I × ℕ))
    (r : I → ℕ) (S : Finset I) (cover : ∀ i, r i ≠ 0 → i ∈ S)
    (d : I → I) (w : I → ℝ)
    (diag : ∀ n j, r n ≤ j → (R (n,j)).2 (d n,j-r n) ≠ 0)
    (other : ∀ n a j k, (R (a,k)).2 (d n,j) ≠ 0 →
      w n < w a ∨ (a = n ∧ j + r n ≤ k)) :
    Module.rank K (LinearMap.ker (mat R)) ≤ ((∑ n ∈ S, r n : ℕ) : Cardinal) := by
  let e : (Σ _ : I, ℕ) ↪ I × ℕ := ⟨fun z => (z.1,z.2),by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl⟩
  let B := (S.sigma fun n => Finset.range (r n)).map e
  have size : B.card = ∑ n ∈ S, r n := by simp [B,Finset.card_sigma]
  have ok (i j) (h : (i,j) ∉ B) : r i ≤ j := by
    by_contra! h'
    exact h (mem_map.mpr ⟨⟨i,j⟩,mem_sigma.mpr ⟨cover i (by omega),mem_range.mpr h'⟩,rfl⟩)
  rw [← size]
  apply single R B (fun z => toLex (w z.1,z.2)) (fun z => (d z.1,z.2-r z.1))
  · rintro ⟨i,j⟩ h
    exact diag i j (ok i j h)
  rintro ⟨n,j⟩ hn ⟨a,k⟩ _ ne nz
  rcases other n a _ k nz with H|⟨rfl,H⟩
  · exact Prod.Lex.left _ _ H
  change j - r a + r a ≤ k at H
  have hj := ok a j hn
  have nj : k ≠ j := fun eq => ne (by rw [eq])
  exact Prod.Lex.right _ (show j < k by omega)
end II197
