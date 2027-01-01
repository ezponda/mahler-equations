import WindowFixedFilters
import AtomBandFamily

/-! Clearing the actual periodic seed occurrences in the arithmetic window. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

def IntegralSeedLabel.order : IntegralSeedLabel → ℕ
  | .impulse => 0
  | .periodic _ _ k _ => k

def IntegralSeedLabel.periodicPart : IntegralSeedLabel → ℕ → K
  | .impulse => fun _ => 0
  | .periodic m positive _ col =>
      letI : NeZero m := ⟨positive.ne'⟩
      fun n => zeroExtension ((chosenSeeds m).v col) (n : ZMod m)

theorem IntegralSeedLabel.part_periodic (a : IntegralSeedLabel) (n : ℕ) :
    a.periodicPart (n+a.conductor) = a.periodicPart n := by
  cases a with
  | impulse => rfl
  | periodic m positive k col =>
    let : NeZero m := ⟨positive.ne'⟩
    simp [IntegralSeedLabel.periodicPart,IntegralSeedLabel.conductor,Nat.cast_add]

theorem IntegralSeedLabel.series_of_periodic (a : IntegralSeedLabel) (ha : a ≠ .impulse) :
    a.series = euler a.order (PowerSeries.mk (fun n => if n = 0 then 0 else a.periodicPart n)) := by
  cases a with
  | impulse => exact (ha rfl).elim
  | periodic m positive k col =>
    let : NeZero m := ⟨positive.ne'⟩
    ext n
    simp only [IntegralSeedLabel.series,IntegralSeedLabel.order,periodicCoeff,coeffEuler,
      eulerLet,PowerSeries.coeff_mk,IntegralSeedLabel.periodicPart]
    split <;> simp_all

/-- Apply the uniform filter to the actual labelled regular occurrences.
The impulse is excluded because it is a single polynomial monomial
and is not removed by the periodic-fibre cancellation. -/
theorem windowClearSeedFibres {ι π : Type}
    (positions : Finset π) (H : π → ℕ) (hH : ∀ j ∈ positions, 0 < H j)
    (budget : ℕ) (P : π → Polynomial ℤ) (W : π → Polynomial K)
    (fact : ∀ j ∈ positions, (boxPolynomial (P j) (H j) : Series) =
      (1-PowerSeries.X^(H j))^budget * (W j : Series))
    (deg : ∀ j ∈ positions, budget*H j+(W j).natDegree = H j*(P j).natDegree)
    (I : Finset ι) (cover : ι → π) (placed : ∀ i ∈ I, cover i ∈ positions)
    (label : ι → IntegralSeedLabel) (dilate : ι → ℕ)
    (regular : ∀ i ∈ I, label i ≠ .impulse)
    (positive : ∀ i ∈ I, 0 < dilate i)
    (divides : ∀ i ∈ I, (label i).conductor*dilate i ∣ H (cover i))
    (cap : ∀ j ∈ positions, ∑ i ∈ I with cover i = j, ((label i).order+1) ≤ budget) :
    ∃ Q : π → Polynomial K,
      (∀ j ∈ positions, (Q j).natDegree ≤ H j*(P j).natDegree) ∧
      (∀ j ∈ positions, (boxPolynomial (P j) (H j) : Series) *
        (∏ i ∈ I with cover i = j, V (dilate i) (label i).series) = (Q j : Series)) ∧
      ∀ n, PowerSeries.coeff n ((∏ j ∈ positions, (boxPolynomial (P j) (H j) : Series)) *
          (∏ i ∈ I, V (dilate i) (label i).series)) =
        ∑ l ∈ positions.finsuppAntidiag n with (∀ j ∈ positions, l j ≤ H j*(P j).natDegree),
          ∏ j ∈ positions, (Q j).coeff (l j) := by
  obtain ⟨Q,hq,hl,hr⟩ := windowFixedFibreCoefficients positions H hH budget P W fact deg
    I cover placed (fun i => (label i).conductor) dilate (fun i => (label i).order)
    (fun i => (label i).periodicPart) positive divides (fun i _ => (label i).part_periodic) cap
  have prodEq (F : Finset ι) (sub : F ⊆ I) :
      ∏ i ∈ F, V (dilate i) (label i).series =
        ∏ i ∈ F, V (dilate i) (euler (label i).order
          (PowerSeries.mk (fun n => if n = 0 then 0 else (label i).periodicPart n))) := by
    apply prod_congr rfl
    intro i hi
    rw [(label i).series_of_periodic (regular i (sub hi))]
  refine ⟨Q,hq,fun j hj => ?_,fun n => ?_⟩
  · rw [prodEq _ (filter_subset _ _)]
    exact hl j hj
  · rw [prodEq I (Finset.Subset.refl _)]
    exact hr n

end ArticleI.Manuscript
