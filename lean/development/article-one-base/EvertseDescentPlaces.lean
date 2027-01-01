import EvertseSubspace
import Mathlib.Data.NNReal.Basic

/-! Local norms and products in the rational form of Evertse's descent. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators NNReal

/-- The selected places of the rationals. The none entry is archimedean. -/
abbrev SelectedPlace (S : Alphabet) := Option S

noncomputable def placeValue {S : Alphabet} (v : SelectedPlace S) (x : ℚ) : ℝ :=
  match v with
  | none => |(x : ℝ)|
  | some p => (padicNorm p.val x : ℝ)

theorem placeValue_nonneg {S : Alphabet} (v : SelectedPlace S) (x : ℚ) :
    0 ≤ placeValue v x := by
  cases v
  · exact abs_nonneg _
  · change 0 ≤ (padicNorm _ x : ℝ)
    exact_mod_cast padicNorm.nonneg x

@[simp] theorem placeValue_zero {S : Alphabet} (v : SelectedPlace S) : placeValue v 0 = 0 := by
  cases v <;> simp [placeValue]

theorem placeValue_pos {S : Alphabet} (hs : PrimeSet S) (v : SelectedPlace S)
    {x : ℚ} (nz : x ≠ 0) : 0 < placeValue v x := by
  cases v with
  | none => exact abs_pos.mpr (by exact_mod_cast nz)
  | some p =>
    have : Fact p.val.Prime := ⟨hs _ p.property⟩
    change 0 < (padicNorm p.val x : ℝ)
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg x) (padicNorm.nonzero nz).symm

theorem placeValue_mul {S : Alphabet} (hs : PrimeSet S) (v : SelectedPlace S) (x y : ℚ) :
    placeValue v (x*y) = placeValue v x * placeValue v y := by
  cases v with
  | none => simp [placeValue,abs_mul]
  | some p =>
    have : Fact p.val.Prime := ⟨hs _ p.property⟩
    simp [placeValue,padicNorm.mul]

@[simp] theorem placeValue_neg {S : Alphabet} (v : SelectedPlace S) (x : ℚ) :
    placeValue v (-x) = placeValue v x := by
  cases v <;> simp [placeValue,padicNorm.neg]

theorem placeValue_add_le {S : Alphabet} (hs : PrimeSet S) (v : SelectedPlace S) (x y : ℚ) :
    placeValue v (x+y) ≤ placeValue v x + placeValue v y := by
  cases v with
  | none => simpa [placeValue] using abs_add_le (x : ℝ) (y : ℝ)
  | some p =>
    have : Fact p.val.Prime := ⟨hs _ p.property⟩
    change (padicNorm p.val (x+y) : ℝ) ≤
      (padicNorm p.val x : ℝ) + (padicNorm p.val y : ℝ)
    exact_mod_cast padicNorm.triangle_ineq x y

theorem placeValue_sum_le {S : Alphabet} (hs : PrimeSet S) (v : SelectedPlace S)
    {I : Type} (A : Finset I) (x : I → ℚ) :
    placeValue v (∑ i ∈ A, x i) ≤ ∑ i ∈ A, placeValue v (x i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (placeValue_add_le hs v _ _).trans (add_le_add_right ih _)

/-- The maximum of the local coordinate norms. The empty maximum is zero. -/
noncomputable def placeMaximum {S : Alphabet} (v : SelectedPlace S)
    {I : Type} (A : Finset I) (x : I → ℤ) : ℝ :=
  (A.sup (fun i => (⟨placeValue v (x i : ℚ),placeValue_nonneg v _⟩ : ℝ≥0)) : ℝ≥0)

theorem placeMaximum_spec {S : Alphabet} (v : SelectedPlace S)
    {I : Type} {A : Finset I} (x : I → ℤ) {i : I} (hi : i ∈ A) :
    placeValue v (x i : ℚ) ≤ placeMaximum v A x :=
  NNReal.coe_le_coe.mpr (le_sup (f := fun i =>
    (⟨placeValue v (x i : ℚ),placeValue_nonneg v _⟩ : ℝ≥0)) hi)

theorem placeMaximum_le {S : Alphabet} (v : SelectedPlace S)
    {I : Type} {A : Finset I} (x : I → ℤ) {C : ℝ} (C0 : 0 ≤ C)
    (bound : ∀ i ∈ A, placeValue v (x i : ℚ) ≤ C) :
    placeMaximum v A x ≤ C := by
  let f (i : I) : ℝ≥0 := ⟨placeValue v (x i : ℚ),placeValue_nonneg v _⟩
  have sup_le : A.sup f ≤ (⟨C,C0⟩ : ℝ≥0) := Finset.sup_le fun i hi => bound i hi
  exact NNReal.coe_le_coe.mpr sup_le

theorem placeMaximum_attained {S : Alphabet} (v : SelectedPlace S)
    {I : Type} {A : Finset I} (hA : A.Nonempty) (x : I → ℤ) :
    ∃ i ∈ A, placeMaximum v A x = placeValue v (x i : ℚ) := by
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup A hA (fun i =>
    (⟨placeValue v (x i : ℚ),placeValue_nonneg v _⟩ : ℝ≥0))
  exact ⟨i,hi,congrArg NNReal.toReal eq⟩

theorem placeMaximum_pos {S : Alphabet} (hs : PrimeSet S) (v : SelectedPlace S)
    {I : Type} {A : Finset I} (hA : A.Nonempty) (x : I → ℤ) (nz : ∀ i ∈ A, x i ≠ 0) :
    0 < placeMaximum v A x := by
  obtain ⟨i,hi⟩ := hA
  exact (placeValue_pos hs v (by exact_mod_cast nz i hi)).trans_le (placeMaximum_spec v x hi)

theorem placeValue_infinite_int {S : Alphabet} (z : ℤ) :
    placeValue (none : SelectedPlace S) (z : ℚ) = (z.natAbs : ℝ) := by
  simp [placeValue, Nat.cast_natAbs]

/-- At the archimedean place the maximum agrees with the usual integer height. -/
theorem placeMaximum_infinite {S : Alphabet} {I : Type} (A : Finset I) (x : I → ℤ) :
    placeMaximum (none : SelectedPlace S) A x = (A.sup fun i => (x i).natAbs : ℕ) := by
  by_cases h : A.Nonempty
  · obtain ⟨i,hi,hmax⟩ := placeMaximum_attained (none : SelectedPlace S) h x
    obtain ⟨j,hj,hjmax⟩ := exists_mem_eq_sup A h (fun k => (x k).natAbs)
    apply le_antisymm
    · rw [hmax,placeValue_infinite_int]
      exact_mod_cast le_sup (f := fun k => (x k).natAbs) hi
    · rw [hjmax,← placeValue_infinite_int (S := S)]
      exact placeMaximum_spec none x hj
  · have eq : A = ∅ := by simpa using h
    subst A
    let f (i : I) : ℝ≥0 := ⟨placeValue (none : SelectedPlace S) (x i : ℚ),
      placeValue_nonneg none _⟩
    change (↑((∅ : Finset I).sup f : ℝ≥0) : ℝ) =
      ((∅ : Finset I).sup (fun i => (x i).natAbs) : ℕ)
    rw [Finset.sup_empty,Finset.sup_empty]
    norm_num [NNReal.bot_eq_zero,bot_eq_zero']

noncomputable def coordinateProduct {I : Type} (S : Alphabet) (A : Finset I)
    (x : I → ℤ) : ℝ :=
  ∏ i ∈ A, ∏ v : SelectedPlace S, placeValue v (x i : ℚ)

noncomputable def maximaProduct {S : Alphabet} {I : Type}
    (A : Finset I) (T : Finset (SelectedPlace S)) (x : I → ℤ) : ℝ :=
  ∏ v ∈ T, placeMaximum v A x

noncomputable def totalProduct {S : Alphabet} {I : Type}
    (A : Finset I) (T : Finset (SelectedPlace S)) (x : I → ℤ) : ℝ :=
  ∏ v ∈ T, placeValue v ((∑ i ∈ A, x i : ℤ) : ℚ)

theorem coordinateProduct_eq {I : Type} (S : Alphabet) (hs : PrimeSet S) (A : Finset I)
    (x : I → ℤ) (nz : ∀ i ∈ A, x i ≠ 0) :
    coordinateProduct S A x = ∏ i ∈ A, (outsideBandMass S (x i).natAbs : ℝ) := by
  unfold coordinateProduct
  apply prod_congr rfl
  intro i hi
  rw [Fintype.prod_option,placeValue_infinite_int]
  exact coordinateOutsideMass S hs (nz i hi)

theorem coordinateProduct_ge_one {I : Type} (S : Alphabet) (hs : PrimeSet S) (A : Finset I)
    (x : I → ℤ) (nz : ∀ i ∈ A, x i ≠ 0) :
    1 ≤ coordinateProduct S A x := by
  rw [coordinateProduct_eq S hs A x nz]
  apply Finset.one_le_prod₀
  intro i _
  exact_mod_cast Nat.succ_le_of_lt (outsideBandMass_pos S (x i).natAbs)

end ArticleI.Manuscript
