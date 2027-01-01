import ArticleIFrozen.RotationSubspace

/-!
# Lemma 5.8 (`rotcopies`): independent rotations

Article I, Section 5 (`orders.tex`, lines 663 to 669). The development states the lemma for a
subspace presented inside the span of a finite list. Here it is stated for a finite-dimensional
subspace, with a direct sum of its translates.

`ArticleI.Moving p` is the space of all power series modulo those whose class modulo rational
functions is fixed by the group `Γ` of roots of unity of `p`-power order. The kernel of the map from
classes of solutions to `Moving p` consists of the classes fixed by `Γ`, so `𝒬_T / I_p` is the image
of the solutions with denominators in `T`, for each `T ⊆ S`; `kernel_iff` records this.
-/

set_option autoImplicit false

open ArticleI

noncomputable section
namespace CandidateI.Printed

/-- A series is zero in `Moving p` when its class modulo rational functions is fixed by `Γ`. -/
theorem kernel_iff (p : ℕ) (f : Series) :
    mobile p f = 0 ↔ ∀ g : Rot p, cl (rotate g f) = cl f := by
  refine (Submodule.Quotient.mk_eq_zero (fixedMod p)).trans (forall_congr' fun g => ?_)
  exact (Submodule.Quotient.eq rational).symm

/-- **Lemma 5.8 (`rotcopies`).** Let `V` be a finite-dimensional subspace of `𝒬_T / I_p`. For each
`k ≥ 1` there are `g₁ = 1, g₂, …, g_k ∈ Γ` for which the sum of the subspaces `g_i V` is direct.
Uses: none. -/
theorem rotated_copies {S : Alphabet} {p : ℕ} (hp : p.Prime) (hS : PrimeSet S)
    (V : Submodule K (Moving p)) [FiniteDimensional K V]
    (inside : ∀ v ∈ V, ∃ f : Series, SolutionOn S f ∧ mobile p f = v) {k : ℕ} (hk : 0 < k) :
    ∃ g : Fin k → Rot p, g ⟨0, hk⟩ = 1 ∧
      iSupIndep fun j => V.map (rotations p (g j)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let v := Module.finBasis K V
  choose f sol eq using fun i => inside (v i) (v i).property
  have le : V ≤ Submodule.span K (Set.range (mobile p ∘ f)) := by
    have same : mobile p ∘ f = fun i => ((v i : V) : Moving p) := funext eq
    rw [same]
    intro x hx
    have := v.mem_span (⟨x, hx⟩ : V)
    have := Submodule.mem_map_of_mem (f := V.subtype) this
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  obtain ⟨g, g0, ind⟩ := R2D1.independentRotationsOnSubspace hp hS f sol V le k
  refine ⟨g, g0, (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr ?_⟩
  intro s x mem sum
  choose y yV yx using fun j : Fin (k + 1) => show ∃ y ∈ V, rotations p (g j) y =
      if j ∈ s then x j else 0 by
    by_cases h : j ∈ s
    · obtain ⟨y, hy, e⟩ := Submodule.mem_map.mp (mem j h)
      exact ⟨y, hy, by rw [ite_eq_left h, e]⟩
    · exact ⟨0, V.zero_mem, by rw [map_zero, ite_eq_right h]⟩
  have zero := ind (fun j => ⟨y j, yV j⟩) (by
    simp only [yx]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact sum)
  intro j hj
  have := yx j
  have z : y j = 0 := congrArg Subtype.val (zero j)
  rw [ite_eq_left hj, z] at this
  rw [← this]
  exact map_zero _

end CandidateI.Printed
