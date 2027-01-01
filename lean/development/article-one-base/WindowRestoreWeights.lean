import WindowRestoreTerms

/-! Reconstruction preserves the signed coefficients. The constant
term of the combined filter appears exactly once. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} {g : X ⊕ Y → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (s : SlotSpec I π positions) [Fintype I] {h : ℕ}
variable (a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h)

theorem RestoredWord.filterWeight
    (separate : ∀ j k (q : positions), s.near j q → s.near k q → j = k)
    (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0)
    (positive : ∀ k ∈ positions, 0 < H k) :
    (∏ k : positions, ((P k.val).coeff (a.filterIndex s k) : K)) =
      (combinedWindowFilter positions H P).coeff 0 *
        ∏ j, ∏ k : positions, ((P k.val).coeff ((a.1.2 j).val.2.2 k).val : K) /
          ((P k.val).coeff 0 : K) := by
  let c (k : positions) : K := (P k.val).coeff 0
  let b (k : positions) : K := (P k.val).coeff (a.filterIndex s k)
  let r (j : I) (k : positions) : K := ((P k.val).coeff ((a.1.2 j).val.2.2 k).val : K)/c k
  have unit (k : positions) : c k ≠ 0 := by
    change ((P k.val).coeff 0 : K) ≠ 0
    exact_mod_cast constant k.val k.property
  have off (j : I) (k : positions) (hj : ¬s.near j k) : r j k = 1 := by
    unfold r
    rw [(a.1.2 j).property.off k hj]
    exact div_self (unit k)
  have read (k : positions) : b k = c k * ∏ j, r j k := by
    by_cases has : ∃ j, s.near j k
    · obtain ⟨j,hj⟩ := has
      rw [prod_eq_single_of_mem j (mem_univ j) (fun i _ ne =>
        off i k (fun hi => ne (separate i j k hi hj)))]
      unfold r b
      rw [a.filterIndex_on s j k hj separate, mul_div_cancel₀ _ (unit k)]
    · have off' (j : I) : ¬s.near j k := fun hj => has ⟨j,hj⟩
      simp only [fun j => off j k (off' j),prod_const_one,mul_one]
      unfold b
      rw [a.filterIndex_off s k off']
  change (∏ k : positions, b k) = _*(∏ j, ∏ k, r j k)
  rw [prod_congr rfl (fun k _ => read k),prod_mul_distrib,prod_comm (s := (univ : Finset positions))]
  congr 1
  rw [combinedWindowFilter_const positions H P positive,Int.cast_prod]
  rw [show (univ : Finset positions) = positions.attach by ext; simp]
  exact prod_attach positions (fun j => ((P j).coeff 0 : K))

theorem RestoredWord.factors :
    (∏ i : copies m, scalarAt e (a.tags s) i *
      PowerSeries.coeff (a.seedIndex s i) (seedAt e (a.tags s) i).series) =
      (∏ j, copyScalar (mixedLabel m (a.1.1 j)) (a.1.2 j).val.1 *
        PowerSeries.coeff (a.1.2 j).val.2.1.val (copySeed (mixedLabel m (a.1.1 j)) (a.1.2 j).val.1).series) *
        a.2.weight := by
  rw [prod_splitCopies m]
  congr 1
  · rw [← Equiv.prod_comp a.1.1]
    apply prod_congr rfl
    intro j _
    unfold scalarAt copyScalar
    rw [a.tag_mixed s,a.seedIndex_mixed s,a.seedSeries_mixed s]

theorem RestoredWord.restore_weight
    (data : ∀ p : Outer e m N, CappedOuter e p positions small H P)
    (separate : ∀ j k (q : positions), s.near j q → s.near k q → j = k)
    (nearSmall : ∀ j k, s.near j k → k.val ∉ small)
    (size : ∀ k : positions, h ≤ H k.val*((P k.val).natDegree))
    (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0)
    (positive : ∀ k ∈ positions, 0 < H k)
    (cover : ∀ j : RayCopy m, copySeed (rayLabel m j) (a.2.val j).1 ≠ .impulse →
      ∃ k ∈ positions ∩ small,
        (copySeed (rayLabel m j) (a.2.val j).1).conductor *
          copyDilation (rayLabel m j) (a.2.val j).1 ∣ H k) :
    (a.restore s data separate nearSmall size constant cover).weight =
      (combinedWindowFilter positions H P).coeff 0 * a.weight s := by
  let coeffs (i : copies m) :=
    PowerSeries.coeff (a.seedIndex s i) (seedAt e (a.tags s) i).series
  let filters : K := ∏ k : positions, ((P k.val).coeff (a.filterIndex s k) : K)
  change (∏ i : copies m, scalarAt e (a.tags s) i) * (filters * ∏ i : copies m, coeffs i) = _
  rw [mul_left_comm,← prod_mul_distrib]
  change filters * (∏ i : copies m, scalarAt e (a.tags s) i *
      PowerSeries.coeff (a.seedIndex s i) (seedAt e (a.tags s) i).series) = _
  rw [a.factors s]
  unfold filters
  rw [a.filterWeight s separate constant positive]
  unfold RestoredWord.weight SlotWord.weight
  simp only [prod_mul_distrib]
  ring

end ArticleI.Manuscript.WindowRawArrays
