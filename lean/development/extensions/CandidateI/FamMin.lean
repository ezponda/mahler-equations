import CandidateI.Thin.Families

/-!
# Lemma 9.6 (`thinfam`): the printed minimum in the choice of `τ_{j+1}`

`CandidateI.Thin.Fam.FamChoice` asks `τ_{j+1} < y_p` for every `y ∈ Λ \ O_j` (pointwise). The
printed choice is `τ_{j+1}` below the minimum of `x_p` on `Λ \ O_j`. The two agree: `Λ \ O_j` is
compact (`fam_compact`) and lies in the simplex, so when it is nonempty `x_p` attains a minimum on
it, which is positive because the set misses `{x_p = 0}` (`fam_disjoint`); a number is below every
value iff it is below the minimum (`succ_min_iff`). So every `FamChoice` satisfies the printed
condition (`famChoice_printed_min`).
-/

namespace CandidateI.FamMin

open CandidateI.Thin.Fam

variable (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
  (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)

include hS hT htr in
/-- On a nonempty `Λ \ O_j` (with `ν > 0`) the coordinate `x_p` attains a positive minimum. -/
theorem min_attained {ν τ : ℝ} (hν : 0 < ν)
    (hne : (limSupport S T \ regions S pS xt ν τ).Nonempty) :
    ∃ y₀ ∈ limSupport S T \ regions S pS xt ν τ, 0 < y₀ pS ∧
      ∀ y ∈ limSupport S T \ regions S pS xt ν τ, y₀ pS ≤ y pS := by
  obtain ⟨y₀, hy₀, hmin⟩ := (fam_compact S hS hT pS xt ν τ).exists_isMinOn hne
    (continuous_apply pS).continuousOn
  refine ⟨y₀, hy₀, ?_, fun y hy => hmin hy⟩
  have h0 : 0 ≤ y₀ pS := (limSupport_sub S hS hT hy₀.1).1 pS
  exact lt_of_le_of_ne h0 (fam_disjoint S hS hT pS xt htr τ hν y₀ hy₀).symm

/-- Below every value of `x_p` on the set iff below its minimum. -/
theorem succ_min_iff {C : Set (S → ℝ)} {y₀ : S → ℝ} (hy₀ : y₀ ∈ C)
    (hmin : ∀ y ∈ C, y₀ pS ≤ y pS) (t : ℝ) : (∀ y ∈ C, t < y pS) ↔ t < y₀ pS :=
  ⟨fun h => h y₀ hy₀, fun h y hy => lt_of_lt_of_le h (hmin y hy)⟩

include hS hT htr in
/-- **The printed choice of `τ_{j+1}`**: for every `FamChoice` and every `j < N` with `Λ \ O_j`
nonempty, `x_p` has a positive minimum on `Λ \ O_j`, attained at some `y₀`, and
`0 < τ_{j+1} < min(τ_j, y₀_p)`. -/
theorem famChoice_printed_min {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N)
    (hne : (limSupport S T \ regions S pS xt (ν j) (τ j)).Nonempty) :
    ∃ y₀ ∈ limSupport S T \ regions S pS xt (ν j) (τ j),
      (∀ y ∈ limSupport S T \ regions S pS xt (ν j) (τ j), y₀ pS ≤ y pS) ∧ 0 < y₀ pS ∧
      0 < τ (j + 1) ∧ τ (j + 1) < τ j ∧ τ (j + 1) < y₀ pS := by
  obtain ⟨y₀, hy₀, hpos, hmin⟩ := min_attained S hS hT pS xt htr (hF.ν_pos j hj) hne
  exact ⟨y₀, hy₀, hmin, hpos, hF.succ_pos j hj, hF.succ_lt j hj, hF.succ_min j hj y₀ hy₀⟩

end CandidateI.FamMin
