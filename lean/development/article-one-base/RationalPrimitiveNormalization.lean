import SubspaceBoundedNormals

/-! Primitive integral representatives of rational normal vectors,
including normals with zero coordinates. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

theorem primitiveIntegralVector {I : Type} [Fintype I] (w : I → ℤ) (hw : w ≠ 0) :
    ∃ (g : ℕ) (z : I → ℤ), 0 < g ∧ z ≠ 0 ∧
      (∀ i, w i = (g : ℤ) * z i) ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) := by
  classical
  have hn : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨j, hj⟩ := hn
  let g := univ.gcd fun i => (w i).natAbs
  have gd (i : I) : g ∣ (w i).natAbs := Finset.gcd_dvd (mem_univ i)
  have gp : 0 < g := Nat.pos_of_dvd_of_pos (gd j) (Int.natAbs_pos.mpr hj)
  let z (i : I) := w i / (g : ℤ)
  have eq (i : I) : w i = (g : ℤ) * z i := by
    have d : (g : ℤ) ∣ w i := by
      rw [← Int.dvd_natAbs]
      exact_mod_cast gd i
    simpa [z, mul_comm] using (Int.ediv_mul_cancel d).symm
  have hz : z ≠ 0 := by
    intro h
    apply hj
    rw [eq j, h]
    simp
  refine ⟨g, z, gp, hz, eq, ?_⟩
  intro k hk
  have dv : g * k ∣ g := by
    apply Finset.dvd_gcd
    intro i _
    have value : (w i).natAbs = g * (z i).natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs (eq i)
    rw [value]
    exact Nat.mul_dvd_mul_left _ (hk i)
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left gp
    (by simpa using dv : g * k ∣ g * 1))

theorem primitiveRationalVector {I : Type} [Fintype I] (y : I → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : I → ℤ), c ≠ 0 ∧ z ≠ 0 ∧
      (∀ i, y i = c * (z i : ℚ)) ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) := by
  classical
  let d := ∏ i, (y i).den
  have dp : 0 < d := prod_pos fun i _ => (y i).pos
  have dn : (d : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have scaled (i : I) : ∃ a : ℤ, (a : ℚ) = (d : ℚ) * y i := by
    obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (y i).den) (mem_univ i)
    refine ⟨(k : ℤ) * (y i).num, ?_⟩
    have den : ((y i).den : ℚ) ≠ 0 := by exact_mod_cast (y i).pos.ne'
    calc
      _ = (k : ℚ) * (y i).num := by push_cast; rfl
      _ = (((y i).den : ℚ) * (k : ℚ)) * ((y i).num / (y i).den) := by
        field_simp
      _ = (d : ℚ) * y i := by rw [← Nat.cast_mul, ← hk, Rat.num_div_den]
  choose w hw using scaled
  have wn : w ≠ 0 := by
    intro eq
    apply hy
    funext i
    have h := hw i
    rw [eq] at h
    exact (mul_eq_zero.mp (show (d : ℚ) * y i = 0 from h.symm)).resolve_left dn
  obtain ⟨g, z, gp, hz, eq, primitive⟩ := primitiveIntegralVector w wn
  have gn : (g : ℚ) ≠ 0 := by exact_mod_cast gp.ne'
  refine ⟨(g : ℚ) / d, z, div_ne_zero gn dn, hz, ?_, primitive⟩
  intro i
  have e : (d : ℚ) * y i = (g : ℚ) * (z i : ℚ) := by
    rw [← hw i, eq i]
    push_cast
    rfl
  calc
    y i = ((d : ℚ) * y i) / d := by field_simp
    _ = ((g : ℚ) * (z i : ℚ)) / d := by rw [e]
    _ = ((g : ℚ) / d) * (z i : ℚ) := mul_div_right_comm ..

theorem primitiveNormalPreservesDot {I : Type} [Fintype I] {y : I → ℚ} {z : I → ℤ}
    {c : ℚ} (hc : c ≠ 0) (read : ∀ i, y i = c * (z i : ℚ)) (x : I → ℤ) :
    (∑ i, y i * (x i : ℚ)) = 0 ↔ (∑ i, z i * x i) = 0 := by
  simp_rw [read, mul_assoc, ← mul_sum, mul_eq_zero, hc, false_or]
  exact_mod_cast (Iff.rfl : ((∑ i, z i * x i) : ℤ) = 0 ↔ _)

end ArticleI.Manuscript
