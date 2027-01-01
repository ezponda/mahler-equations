import FilterFibres

/-! A single filter choice serves every labelled allocation of interior
copies. The choices are made before the coefficient and allocation. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Polynomial

/-- Select the actual integer filters with a uniform aggregate mass
bound and their exact polynomial factorizations. -/
theorem windowChooseFixedFilters {π : Type} (positions : Finset π)
    (S : Alphabet) (hs : PrimeSet S) (budget N : ℕ) :
    ∃ B : ℕ, ∀ H : π → ℕ, (∀ j ∈ positions, 0 < H j) →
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
  refine ⟨B,fun H pos => ?_⟩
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

/-- For filters fixed in advance, every valid assignment has the
displayed degree cap and exact coefficient identity after regrouping.
The same polynomials work with every allocation and window index. -/
theorem windowFixedFibreCoefficients {ι π : Type}
    (positions : Finset π) (H : π → ℕ) (hH : ∀ j ∈ positions, 0 < H j)
    (budget : ℕ) (P : π → Polynomial ℤ) (W : π → Polynomial K)
    (factor : ∀ j ∈ positions, (boxPolynomial (P j) (H j) : Series) =
      (1-PowerSeries.X^(H j))^budget * (W j : Series))
    (deg : ∀ j ∈ positions, budget*H j+(W j).natDegree = H j*(P j).natDegree)
    (I : Finset ι) (cover : ι → π) (placed : ∀ i ∈ I, cover i ∈ positions)
    (period dilate order : ι → ℕ) (u : ι → ℕ → K)
    (positive : ∀ i ∈ I, 0 < dilate i)
    (divides : ∀ i ∈ I, period i*dilate i ∣ H (cover i))
    (per : ∀ i ∈ I, ∀ n : ℕ, u i (n+period i) = u i n)
    (cap : ∀ j ∈ positions, ∑ i ∈ I with cover i = j, (order i+1) ≤ budget) :
    let f := fun i => V (dilate i) (euler (order i)
      (PowerSeries.mk (fun n => if n = 0 then 0 else u i n)))
    ∃ Q : π → Polynomial K,
      (∀ j ∈ positions, (Q j).natDegree ≤ H j*(P j).natDegree) ∧
      (∀ j ∈ positions, (boxPolynomial (P j) (H j) : Series) *
        (∏ i ∈ I with cover i = j, f i) = (Q j : Series)) ∧
      ∀ n, PowerSeries.coeff n ((∏ j ∈ positions, (boxPolynomial (P j) (H j) : Series)) *
          (∏ i ∈ I, f i)) =
        ∑ l ∈ positions.finsuppAntidiag n with (∀ j ∈ positions, l j ≤ H j*(P j).natDegree),
          ∏ j ∈ positions, (Q j).coeff (l j) := by
  obtain ⟨Q,hq,hl,hr⟩ := filteredPeriodicFibres I positions cover placed H (fun _ => budget)
    hH W period dilate order u positive divides per cap
  refine ⟨Q,fun j hj => deg j hj ▸ hq j hj,?_,?_⟩
  · intro j hj
    rw [factor j hj]
    exact hl j hj
  · intro n
    rw [prod_congr rfl factor,hr]
    congr 1
    ext l
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h j hj => deg j hj ▸ h j hj,fun h j hj => (deg j hj).symm ▸ h j hj⟩

end ArticleI.Manuscript
