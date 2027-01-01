import Core.Cost197
noncomputable section
namespace II197
open Finset Filter II105 Cardinal
open scoped Classical
variable {K E I D : Type} [Field K] [Field E] [Algebra K E]

theorem cor63 (s : ℕ → I × ℕ → AffineRow K (I × ℕ)) (v : ℕ → I × ℕ → E)
    (step : ∀ h i, v h i = rowValue (s h i) (v (h+1)))
    (deep : ∀ᶠ h in atTop, AlgebraicIndependent K (v h))
    (V : Finset D) (nv : V.Nonempty)
    (P : D → Polynomial K) (x : ℕ → I → K)
    (inj : Function.Injective (fun a : ℕ × I => x a.1 a.2))
    (S : D → ℕ → Finset I)
    (cover : ∀ d ∈ V, ∀ h n, (P d).rootMultiplicity (x h n) ≠ 0 → n ∈ S d h)
    (dest : D → I → I) (w : D → I → ℝ)
    (diag : ∀ d ∈ V, ∀ h n j, (P d).rootMultiplicity (x h n) ≤ j →
      (s h (n,j)).2 (dest d n,j-(P d).rootMultiplicity (x h n)) ≠ 0)
    (other : ∀ d ∈ V, ∀ h n a j k, (s h (a,k)).2 (dest d n,j) ≠ 0 →
      w d n < w d a ∨ (a = n ∧ j + (P d).rootMultiplicity (x h n) ≤ k)) :
    let cost := fun h d => ∑ n ∈ S d h, (P d).rootMultiplicity (x h n)
    let L := sSup (Set.range fun N : ℕ => ∑ h ∈ range N, V.inf' nv (cost h))
    (∀ d ∈ V, L ≤ (P d).natDegree) ∧
    (∃ T : Set (I × ℕ), #(↥(Tᶜ : Set (I × ℕ))) ≤ L ∧ AlgebraicIndependent K
      (fun i : T => v 0 i.val)) ∧
    (∀ n : ℕ, ∀ u : Fin n ↪ I × ℕ, (n : Cardinal) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (v 0 ∘ u))) + L) := by
  intro cost L
  let loss (h) := V.inf' nv (cost h)
  let A := Set.range fun N : ℕ => ∑ h ∈ range N, loss h
  have up (d) (hd : d ∈ V) : (P d).natDegree ∈ upperBounds A := by
    rintro _ ⟨N,rfl⟩
    exact (sum_le_sum (fun h _ => Finset.inf'_le (cost h) hd)).trans (budget (P d) x inj (S d) N)
  have bd : BddAbove A := ⟨_,up nv.choose nv.choose_spec⟩
  have H (h : ℕ) : Module.rank K (LinearMap.ker (mat (s h))) ≤ loss h := by
    obtain ⟨d,hd,eq⟩ := Finset.exists_mem_eq_inf' nv (cost h)
    unfold loss
    rw [eq]
    exact pivotCost (s h) (fun n => (P d).rootMultiplicity (x h n)) (S d h)
      (cover d hd h) (dest d) (w d) (diag d hd h) (other d hd h)
  obtain ⟨T,card,ai⟩ := total s v step deep loss L
    (fun h => le_csSup bd ⟨h,rfl⟩) H
  exact ⟨fun d hd => csSup_le (Set.range_nonempty _) (up d hd),⟨T,card,ai⟩,
    fun _ u => finiteLoss (v 0) T L card ai u⟩
end II197
