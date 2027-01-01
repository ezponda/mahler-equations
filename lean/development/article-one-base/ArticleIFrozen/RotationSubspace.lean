import Exact.IndependentRotations

/-! The finite-dimensional subspace formulation of the independent-rotation step. -/

namespace ArticleI.R2D1

open scoped BigOperators

/-- The subspace is presented inside the moving classes by a finite list of
actual normalized solutions. The rotations are chosen without a height bound. -/
theorem independentRotationsOnSubspace {S : Alphabet} {p : ℕ} (hp : p.Prime)
    (hs : PrimeSet S) {ι : Type} [Fintype ι] (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (U : Submodule K (Moving p))
    (inside : U ≤ Submodule.span K (Set.range (mobile p ∘ f))) (k : ℕ) :
    ∃ g : Fin (k + 1) → Rot p, g 0 = 1 ∧
      ∀ v : Fin (k + 1) → U,
        (∑ j, rotations p (g j) (v j).val) = 0 → ∀ j, v j = 0 := by
  classical
  let W := Submodule.span K (Set.range (mobile p ∘ f))
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K U := Submodule.finiteDimensional_of_le inside
  have escape : EscapesOn (rotations p) U := by
    intro V _ x hx stay
    exact scalarEscape hp hs sol V x (inside hx) stay
  obtain ⟨g, ⟨j, hj⟩, independent⟩ := independentCopies (rotations p) (rootsPeriodic hp) U escape k
  let e := Equiv.swap (0 : Fin (k + 1)) j
  refine ⟨g ∘ e, ?_, ?_⟩
  · simpa [e] using hj
  · intro v zero i
    let v' := v ∘ e.symm
    have eq : ∑ j, rotations p (g j) (v' j).val = 0 := by
      rw [← Equiv.sum_comp e (fun j => rotations p (g j) (v' j).val)]
      simpa [v'] using zero
    simpa [v'] using independent v' eq (e i)

end ArticleI.R2D1
