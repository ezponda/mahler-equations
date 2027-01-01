import RationalPrimitiveNormalization
import EvertseLocalProduct

/-! Projective height and the normalized product of forms over the rationals. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

private theorem scaleIntegralOfPrimitive {I : Type} [Fintype I] (x z : I → ℤ)
    (primitive : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1)
    {c : ℚ} (eq : ∀ i, (x i : ℚ) = c * z i) : c.den = 1 := by
  apply primitive
  intro i
  have read : (x i : ℚ) * c.den = (c.num : ℚ) * z i := by
    have h := Rat.num_div_den c
    have dn : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.pos.ne'
    have h' := (div_eq_iff dn).mp h
    rw [eq i, mul_right_comm, ← h']
  have castRead : x i * (c.den : ℤ) = c.num * z i := by exact_mod_cast read
  have naturalRead := congrArg Int.natAbs castRead
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at naturalRead
  have dvd : c.den ∣ c.num.natAbs * (z i).natAbs :=
    ⟨(x i).natAbs, by rw [← naturalRead, mul_comm]⟩
  exact c.reduced.symm.dvd_of_dvd_mul_left dvd

theorem primitiveProjectiveHeightUnique {I : Type} [Fintype I]
    (x z : I → ℤ) (px : ∀ k : ℕ, (∀ i, k ∣ (x i).natAbs) → k = 1)
    (pz : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1)
    {c : ℚ} (cn : c ≠ 0) (eq : ∀ i, (x i : ℚ) = c * z i) :
    minimalTupleHeight x = minimalTupleHeight z := by
  have den := scaleIntegralOfPrimitive x z pz eq
  have reverseEq (i : I) : (z i : ℚ) = c⁻¹ * x i := by
    rw [eq i, ← mul_assoc, inv_mul_cancel₀ cn, one_mul]
  have revDen := scaleIntegralOfPrimitive z x px reverseEq
  have cint : c = (c.num : ℚ) := by
    exact (by simpa only [den, Nat.cast_one, div_one] using (Rat.num_div_den c).symm)
  have dint : c⁻¹ = ((c⁻¹).num : ℚ) := by
    nth_rw 1 [← Rat.num_div_den c⁻¹]
    rw [revDen, Nat.cast_one, div_one]
  have coef : c.num * (c⁻¹).num = 1 := by
    exact_mod_cast (show (c.num : ℚ) * ((c⁻¹).num : ℚ) = 1 by
      rw [← cint, ← dint, mul_inv_cancel₀ cn])
  have absCoef := congrArg Int.natAbs coef
  rw [Int.natAbs_mul, Int.natAbs_one] at absCoef
  have habs : c.num.natAbs = 1 := Nat.dvd_one.mp ⟨_, absCoef.symm⟩
  have absEq (i : I) : (x i).natAbs = (z i).natAbs := by
    have intEq : x i = c.num * z i := by
      exact_mod_cast (show (x i : ℚ) = (c.num : ℚ) * (z i : ℚ) by rw [eq i, ← cint])
    rw [intEq, Int.natAbs_mul, habs, one_mul]
  simp only [minimalTupleHeight, absEq]

/-- Every nonzero rational tuple has a primitive integral representative. -/
def IsPrimitiveRepresentative {I : Type} (y : I → ℚ) (z : I → ℤ) : Prop :=
  z ≠ 0 ∧ (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i, y i = c * z i

theorem existsPrimitiveRepresentative {I : Type} [Fintype I] {y : I → ℚ} (hy : y ≠ 0) :
    ∃ z, IsPrimitiveRepresentative y z := by
  obtain ⟨c, z, hc, hz, eq, p⟩ := primitiveRationalVector y hy
  exact ⟨z, hz, p, c, hc, eq⟩

noncomputable def rationalProjectiveHeight {I : Type} [Fintype I] (y : I → ℚ) : ℕ :=
  open Classical in
  if hy : y = 0 then 0 else minimalTupleHeight (existsPrimitiveRepresentative hy).choose

theorem rationalProjectiveHeight_eq {I : Type} [Fintype I] {y : I → ℚ} {z : I → ℤ}
    (h : IsPrimitiveRepresentative y z) : rationalProjectiveHeight y = minimalTupleHeight z := by
  obtain ⟨zn, zp, c, cn, eq⟩ := h
  have yn : y ≠ 0 := by
    intro hy
    apply zn
    funext i
    have e := eq i
    rw [hy] at e
    have zi := (mul_eq_zero.mp e.symm).resolve_left cn
    exact_mod_cast zi
  rw [rationalProjectiveHeight, dif_neg yn]
  obtain ⟨_, wp, d, dn, rel⟩ := (existsPrimitiveRepresentative yn).choose_spec
  apply primitiveProjectiveHeightUnique _ _ wp zp (c := c / d) (div_ne_zero cn dn)
  intro i
  have e := (rel i).symm.trans (eq i)
  field_simp
  linear_combination e

theorem minimalTupleHeight_pos {I : Type} [Fintype I] {x : I → ℤ} (hx : x ≠ 0) :
    0 < minimalTupleHeight x := by
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hn
  exact (Int.natAbs_pos.mpr hi).trans_le
    (le_sup (s := univ) (f := fun i => (x i).natAbs) (mem_univ i))

theorem primitiveFinitePlaceMaximum {I : Type} [Fintype I] {S : Alphabet}
    (hs : PrimeSet S) (p : S) (z : I → ℤ)
    (primitive : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) :
    placeMaximum (some p) univ z = 1 := by
  have : Fact p.val.Prime := ⟨hs p.val p.property⟩
  apply le_antisymm
  · apply placeMaximum_le (some p) z (by norm_num)
    intro i _
    change (padicNorm p.val (z i : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (p := p.val) (z i)
  · obtain ⟨i, hi⟩ := primitiveCoordinateUnit z primitive (hs p.val p.property)
    have h := placeMaximum_spec (some p) z (mem_univ i)
    change (padicNorm p.val (z i : ℚ) : ℝ) ≤ _ at h
    simpa [hi] using h

end ArticleI.Manuscript
