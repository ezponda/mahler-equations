import PeriodicSeeds

/-! Local polynomial clearing at every position of the signed filter. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset
open scoped Classical
variable {ι π : Type}

theorem filteredPeriodicFibres
    (I : Finset ι) (positions : Finset π) (cover : ι → π)
    (placed : ∀ i ∈ I, cover i ∈ positions)
    (H budget : π → ℕ) (hH : ∀ j ∈ positions, 0 < H j)
    (W : π → Polynomial K)
    (period dilate order : ι → ℕ) (u : ι → ℕ → K)
    (positive : ∀ i ∈ I, 0 < dilate i)
    (divides : ∀ i ∈ I, period i * dilate i ∣ H (cover i))
    (per : ∀ i ∈ I, ∀ n : ℕ, u i (n+period i) = u i n)
    (cap : ∀ j ∈ positions, ∑ i ∈ I with cover i = j, (order i+1) ≤ budget j) :
    let f := fun i => V (dilate i) (euler (order i)
      (PowerSeries.mk (fun n => if n = 0 then 0 else u i n)))
    let F := fun j => (1-PowerSeries.X^(H j))^(budget j) * (W j : Series)
    ∃ Q : π → Polynomial K,
      (∀ j ∈ positions, (Q j).natDegree ≤ budget j*H j+(W j).natDegree) ∧
      (∀ j ∈ positions, F j * (∏ i ∈ I with cover i = j, f i) = (Q j : Series)) ∧
      ∀ n, PowerSeries.coeff n ((∏ j ∈ positions, F j)*(∏ i ∈ I, f i)) =
        ∑ l ∈ positions.finsuppAntidiag n with
            (∀ j ∈ positions, l j ≤ budget j*H j+(W j).natDegree),
          ∏ j ∈ positions, (Q j).coeff (l j) := by
  dsimp only
  let f := fun i => V (dilate i) (euler (order i)
    (PowerSeries.mk (fun n => if n = 0 then 0 else u i n)))
  let F := fun j => (1-PowerSeries.X^(H j))^(budget j) * (W j : Series)
  have ex (j : π) (hj : j ∈ positions) := clearPeriodicPosition
    (I.filter fun i => cover i = j) (H j) (budget j) (hH j hj) (W j)
    period dilate order u
    (fun i hi => positive i (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2 ▸ divides i (mem_filter.mp hi).1)
    (fun i hi => per i (mem_filter.mp hi).1) (cap j hj)
  choose q b h using ex
  let Q : π → Polynomial K := fun j => if hj : j ∈ positions then q j hj else 0
  have coeffBound (j : π) (hj : j ∈ positions) : (Q j).natDegree ≤ budget j*H j+(W j).natDegree := by simpa [Q,hj] using b j hj
  have group (j : π) (hj : j ∈ positions) : F j * (∏ i ∈ I with cover i = j, f i) =
      (Q j : Series) := by simpa [Q,hj,F,f] using h j hj
  refine ⟨Q,coeffBound,group,?_⟩
  intro n
  change PowerSeries.coeff n ((∏ j ∈ positions, F j)*(∏ i ∈ I, f i)) = _
  rw [← prod_fiberwise_of_maps_to placed f,← prod_mul_distrib]
  rw [prod_congr rfl group,PowerSeries.coeff_prod]
  simp only [Polynomial.coeff_coe]
  symm
  apply sum_subset (filter_subset _ _)
  intro l hl outside
  have fail : ∃ j ∈ positions, budget j*H j+(W j).natDegree < l j := by
    simpa [mem_filter,hl,not_forall,not_le] using outside
  obtain ⟨j,hj,hlt⟩ := fail
  exact prod_eq_zero hj
    (Polynomial.coeff_eq_zero_of_natDegree_lt ((coeffBound j hj).trans_lt hlt))

end ArticleI.Manuscript
