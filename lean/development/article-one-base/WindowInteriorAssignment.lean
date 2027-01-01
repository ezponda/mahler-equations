import WindowFilterProduct
import WindowSeedFibres

/-! A fixed choice of covering position for each interior seed occurrence. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

/-- Choose one covering position per regular interior occurrence. A
covering small position of least size takes priority. The assignment is a function
of the occurrence labels and does not add a summation index. -/
theorem windowAssignInteriorMin {ι π : Type} (I : Finset ι) (positions small : Finset π)
    (H : π → ℕ) (label : ι → IntegralSeedLabel) (dilate : ι → ℕ)
    (D k₀ : ℕ) (count : I.card ≤ D) (orders : ∀ i ∈ I, (label i).order ≤ k₀) :
    ∃ (inside : Finset ι) (cover : inside → π),
      (∀ i, i ∈ inside ↔ i ∈ I ∧ label i ≠ .impulse ∧
        ∃ j ∈ positions, (label i).conductor * dilate i ∣ H j) ∧
      (∀ i, cover i ∈ positions ∧
        (label i.val).conductor * dilate i.val ∣ H (cover i)) ∧
      (∀ i : inside, (∃ j ∈ positions ∩ small,
        (label i.val).conductor * dilate i.val ∣ H j) → cover i ∈ small) ∧
      (∀ i : inside, ∀ j ∈ positions ∩ small,
        (label i.val).conductor * dilate i.val ∣ H j → H (cover i) ≤ H j) ∧
      (∀ j : π, ∑ i : inside with cover i = j, ((label i.val).order+1) ≤ D*(k₀+1)) := by
  let eligible (i : ι) :=
    positions.filter (fun j => (label i).conductor * dilate i ∣ H j)
  let inside := I.filter (fun i => label i ≠ .impulse ∧ (eligible i).Nonempty)
  have read (i : ι) : i ∈ inside ↔ i ∈ I ∧ label i ≠ .impulse ∧
      ∃ j ∈ positions, (label i).conductor * dilate i ∣ H j := by
    simp [inside,eligible,Finset.Nonempty]
  have ex (i : inside) : ∃ j : π, j ∈ eligible i.val ∧
      ((eligible i.val ∩ small).Nonempty → j ∈ small) ∧
      (∀ k ∈ eligible i.val ∩ small, H j ≤ H k) := by
    by_cases h : (eligible i.val ∩ small).Nonempty
    · obtain ⟨j,hj,best⟩ := exists_min_image (eligible i.val ∩ small) H h
      exact ⟨j,(mem_inter.mp hj).1,(fun _ => (mem_inter.mp hj).2),best⟩
    · obtain ⟨j,hj,dv⟩ := ((read _).mp i.property).2.2
      exact ⟨j,mem_filter.mpr ⟨hj,dv⟩,(fun hc => (h hc).elim),fun k hk => (h ⟨k,hk⟩).elim⟩
  choose cover chosen using ex
  have large : Fintype.card inside ≤ D := by
    simpa using (card_le_card (filter_subset _ I)).trans count
  refine ⟨inside,cover,read,fun i => mem_filter.mp (chosen i).1,?_,?_,?_⟩
  · intro i exSmall
    obtain ⟨j,hj,dv⟩ := exSmall
    exact (chosen i).2.1 ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hj).1,dv⟩,(mem_inter.mp hj).2⟩⟩
  · intro i j hj dv
    exact (chosen i).2.2 _ (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hj).1,dv⟩,(mem_inter.mp hj).2⟩)
  · intro j
    calc
      _ ≤ ∑ _i : inside with cover _i = j, (k₀+1) :=
        sum_le_sum (fun i _ => Nat.succ_le_succ (orders _ ((read _).mp i.property).1))
      _ = ((univ : Finset inside).filter (fun i => cover i = j)).card*(k₀+1) := by
        simp [sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simpa using large))

/-- Choose one covering position per regular interior occurrence. A
covering small position takes priority. The assignment is a function
of the occurrence labels and does not add a summation index. -/
theorem windowAssignInterior {ι π : Type} (I : Finset ι) (positions small : Finset π)
    (H : π → ℕ) (label : ι → IntegralSeedLabel) (dilate : ι → ℕ)
    (D k₀ : ℕ) (count : I.card ≤ D) (orders : ∀ i ∈ I, (label i).order ≤ k₀) :
    ∃ (inside : Finset ι) (cover : inside → π),
      (∀ i, i ∈ inside ↔ i ∈ I ∧ label i ≠ .impulse ∧
        ∃ j ∈ positions, (label i).conductor * dilate i ∣ H j) ∧
      (∀ i, cover i ∈ positions ∧
        (label i.val).conductor * dilate i.val ∣ H (cover i)) ∧
      (∀ i : inside, (∃ j ∈ positions ∩ small,
        (label i.val).conductor * dilate i.val ∣ H j) → cover i ∈ small) ∧
      (∀ j : π, ∑ i : inside with cover i = j, ((label i.val).order+1) ≤ D*(k₀+1)) := by
  obtain ⟨inside,cover,read,valid,prefer,_,cost⟩ :=
    windowAssignInteriorMin I positions small H label dilate D k₀ count orders
  exact ⟨inside,cover,read,valid,prefer,cost⟩

/-- The selected assignment removes all high periodic fibres for the
actual integral seeds using the same combined filter. -/
theorem windowActualInteriorFibre {ι π : Type} (I : Finset ι) (positions small : Finset π)
    (H : π → ℕ) (hH : ∀ j ∈ positions, 0 < H j)
    (label : ι → IntegralSeedLabel) (dilate : ι → ℕ)
    (D k₀ : ℕ) (count : I.card ≤ D) (orders : ∀ i ∈ I, (label i).order ≤ k₀)
    (positive : ∀ i ∈ I, 0 < dilate i) (P : π → Polynomial ℤ) (W : π → Polynomial K)
    (fact : ∀ j ∈ positions, (boxPolynomial (P j) (H j) : Series) =
      (1-PowerSeries.X^(H j))^(D*(k₀+1)) * (W j : Series))
    (deg : ∀ j ∈ positions, D*(k₀+1)*H j+(W j).natDegree = H j*(P j).natDegree) :
    ∃ (inside : Finset ι) (cover : inside → π) (Q : π → Polynomial K),
      (∀ i, i ∈ inside ↔ i ∈ I ∧ label i ≠ .impulse ∧
        ∃ j ∈ positions, (label i).conductor*dilate i ∣ H j) ∧
      (∀ i, cover i ∈ positions ∧
        (label i.val).conductor*dilate i.val ∣ H (cover i)) ∧
      (∀ i : inside, (∃ j ∈ positions ∩ small,
        (label i.val).conductor*dilate i.val ∣ H j) → cover i ∈ small) ∧
      (∀ j ∈ positions, (Q j).natDegree ≤ H j*(P j).natDegree) ∧
      ∀ n : ℕ, PowerSeries.coeff n ((combinedWindowFilter positions H P : Series) *
          (∏ i : inside, V (dilate i.val) (label i.val).series)) =
        ∑ l ∈ positions.finsuppAntidiag n with (∀ j ∈ positions, l j ≤ H j*(P j).natDegree),
          ∏ j ∈ positions, (Q j).coeff (l j) := by
  obtain ⟨inside,cover,read,valid,prefer,budget⟩ :=
    windowAssignInterior I positions small H label dilate D k₀ count orders
  obtain ⟨Q,hq,_,hr⟩ := windowClearSeedFibres positions H hH (D*(k₀+1)) P W fact deg
    (univ : Finset inside) cover (fun i _ => (valid i).1) (fun i => label i.val)
    (fun i => dilate i.val) (fun i _ => ((read _).mp i.property).2.1)
    (fun i _ => positive _ ((read _).mp i.property).1) (fun i _ => (valid i).2)
    (fun j _ => budget j)
  refine ⟨inside,cover,Q,read,valid,prefer,hq,?_⟩
  intro n
  unfold combinedWindowFilter
  rw [show ((∏ j ∈ positions, boxPolynomial (P j) (H j) : Polynomial K) : Series) =
      ∏ j ∈ positions, (boxPolynomial (P j) (H j) : Series) from
    map_prod Polynomial.coeToPowerSeries.ringHom _ _]
  exact hr n

end ArticleI.Manuscript
