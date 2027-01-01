import WindowFixedFilters

noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Polynomial

/-- Select the mass before every finite catalogue and all its box sizes.
The same bound works at each position of every catalogue. -/
theorem windowChooseUniformFilters (S : Alphabet) (hs : PrimeSet S) (budget N : ℕ) :
    ∃ B : ℕ, ∀ {π : Type} (positions : Finset π) (H : π → ℕ), (∀ j ∈ positions, 0 < H j) →
      ∃ (P : π → Polynomial ℤ) (W : π → Polynomial K),
        (∀ j ∈ positions, 0 < (P j).coeff 0 ∧
          (P j).natDegree ≤ (∏ p ∈ S, p^(N+1))*(budget+1) ∧ filterMass (P j) ≤ B ∧
          ∀ e ∈ (P j).support, e ≠ 0 → ∀ p ∈ S,
            e * (H j / p^(H j).factorization p) ≡ 1 [MOD p^(N+1)]) ∧
        (∀ j ∈ positions, (boxPolynomial (P j) (H j) : Series) =
            (1-PowerSeries.X^(H j))^budget * (W j : Series) ∧
          budget*H j+(W j).natDegree = H j*(P j).natDegree) ∧
        ∏ j ∈ positions, filterMass (P j) ≤ B^positions.card := by
  obtain ⟨B,make⟩ := boxFilter budget N S hs
  refine ⟨B,fun {π} positions H pos => ?_⟩
  have chooseAt (j : π) (hj : j ∈ positions) := make (H j) (pos j hj)
  choose p hp using chooseAt
  let P (j : π) := if hj : j ∈ positions then p j hj else 0
  have atP (j : π) (hj : j ∈ positions) : P j = p j hj := dif_pos hj
  have factor (j : π) (hj : j ∈ positions) :
      ∃ W : Polynomial K, (boxPolynomial (P j) (H j) : Series) =
        (1-PowerSeries.X^(H j))^budget * (W : Series) ∧
        budget*H j+W.natDegree = H j*(P j).natDegree := by
    rw [atP j hj]
    exact boxPolynomialFactor _ _ _ (pos j hj) (hp j hj).1.ne' (hp j hj).2.1
  choose v hv using factor
  let W (j : π) := if hj : j ∈ positions then v j hj else 0
  refine ⟨P,W,?_,?_,?_⟩
  · intro j hj
    rw [atP j hj]
    exact ⟨(hp j hj).1,(hp j hj).2.2.1,(hp j hj).2.2.2.1,(hp j hj).2.2.2.2⟩
  · intro j hj
    simpa only [W,dif_pos hj] using hv j hj
  · rw [← prod_const]
    apply prod_le_prod
    intro j hj
    rw [atP j hj]
    exact (hp j hj).2.2.2.1

end ArticleI.Manuscript
