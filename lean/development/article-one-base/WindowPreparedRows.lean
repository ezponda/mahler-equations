import WindowLocalValues
import WindowCommonScales

/-! Read any actual row entry of a prepared signed grid. The
conductor valuation bound is paid from the fixed conductor cap. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I X Y : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L ρ δ mesh : ℝ} {M F B k₀ w stride mass : ℕ}
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ} {regular : Finset I}

theorem SignedSampleGrid.rowValue
    (b : SignedSampleGrid a L ρ δ mesh G F B M (k₀+1) w stride mass regular e P₀)
    (hs : PrimeSet S) (large : 1 < L)
    (label : X → IntegralSeedLabel) (R : X → RowRing S) (v : Y → S →₀ ℕ) {A : ℕ}
    (support : ∀ N, WindowTagSupports e N v F A)
    (shape : ∀ j n t, t ∈ (e j).terms n ↔ (e j).smooth t ≤ n)
    (dictionary : ∀ i, ∃ E : (e (.inl i)).Tag ≃ (S →₀ ℕ), ∀ t,
      (e (.inl i)).initial t = 1 ∧ (e (.inl i)).smooth t = index S (E t) ∧
        (e (.inl i)).scalar t = MvPowerSeries.coeff (E t) (R i) ∧ (e (.inl i)).seed t = label i)
    (res : I → WindowResidue M) (cell : I → Fin (k₀+1))
    (m : P₀.support) (j : I) (i : MixedCopy m.val)
    (room : j ∈ regular → ∀ d : GoodNearChoices a j b.filters (label i.1).conductor B,
      d.val.total (a j) L δ < b.grid.u j (res j) (cell j)*index S (a j)) :
    let u j := b.grid.u j (res j) (cell j)
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    let N := (∑ j, s.target j)+w
    rowEntry (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := b.filters) s j i =
      localWindowValue b.filters a L δ B regular j (label i.1) (R i.1) (u j) := by
  intro u s N
  obtain ⟨E,data⟩ := dictionary i.1
  let ord := Fintype.card (WindowBoxTag S G I)
  have cut := b.coefficients res cell
  have up : 0 < u j := by
    by_cases hj : j ∈ regular
    · exact Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans large) ρ).trans_le
        (b.grid.unit j hj (res j) (cell j)).1)
    · change 0 < b.grid.u j (res j) (cell j)
      rw [b.grid.impulse j hj]
      exact Nat.one_pos
  have output : u j*index S (a j) ≤ N :=
    (single_le_sum (f := fun j => u j*index S (a j)) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans (Nat.le_add_right _ _)
  have N1 : 1 ≤ N := Nat.succ_le_of_lt ((Nat.mul_pos up (indexPos hs (a j))).trans_le output)
  have pbudget (p : S) : (label i.1).conductor.factorization p.val+ord ≤ F+ord := by
    have cond : (label i.1).conductor ≤ F := by
      let z := E.symm 0
      have ez : (e (.inl i.1)).smooth z = 1 := by
        rw [(data z).2.1,show E z = 0 from E.apply_symm_apply _]
        simp [ArticleI.index]
      have mem := (shape _ _ _).mpr (ez ▸ N1)
      have h := ((support N).conductor _ _ mem).2
      rwa [(data z).2.2.2] at h
    have prime := hs p.val p.property
    have lpos := (label i.1).conductor_pos
    have div := (prime.pow_dvd_iff_le_factorization lpos.ne').mpr (le_refl ((label i.1).conductor.factorization p.val))
    exact Nat.add_le_add_right ((Nat.lt_pow_self prime.one_lt).le.trans ((Nat.le_of_dvd lpos div).trans cond)) _
  exact rowEntry_localValue b.filters hs b.cover regular M F B (k₀+1) ord
    b.grid res cell v j i (label i.1) E (R i.1)
    (support _) (shape _) data pbudget b.boxCap (card_le_univ _) b.crt
    (fun p hp => (b.constant p hp).ne') large room (Nat.le_add_right _ _) cut.2.2.1

end ArticleI.Manuscript.WindowRawArrays
