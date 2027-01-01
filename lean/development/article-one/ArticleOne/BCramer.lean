import ArticleOne.BMinor
noncomputable section
namespace I6B
open ArticleI Matrix
open scoped Classical
variable {I X : Type} [Fintype I]

def height (k H : ℕ) := k.factorial * H^k

def smallInt (H : ℕ) (x : K) := ∃ z : ℤ, (z : K) = x ∧ z.natAbs ≤ H

theorem det_small (A : Matrix I I K) (H : ℕ) (h : ∀ i j, smallInt H (A i j)) :
    smallInt (height (Fintype.card I) H) A.det := by
  choose z hz b using h
  let B : Matrix I I ℤ := Matrix.of z
  refine ⟨B.det,?_,?_⟩
  · have eq : (Int.castRingHom K).mapMatrix B = A := Matrix.ext hz
    rw [← eq,← RingHom.map_det]; rfl
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ • ∏ i, B (σ i) i : ℤ).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm I, H^Fintype.card I := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Units.smul_def,smul_eq_mul,Int.natAbs_mul]
      have one : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [one,one_mul,show (∏ i, B (σ i) i).natAbs = ∏ i, (B (σ i) i).natAbs from map_prod Int.natAbsHom _ _]
      simpa using Finset.prod_le_prod (s := Finset.univ)
        (f := fun i => (B (σ i) i).natAbs) (g := fun _ => H) (fun i _ => b (σ i) i)
    _ = _ := by simp [height,Fintype.card_perm]

theorem clear_matrix (A : Matrix I I K) (H : ℕ) (h : ∀ i j, smallInt H (A i j))
    (det : IsUnit A.det) :
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ height (Fintype.card I) H ∧
      ∀ v : I → K, (∀ i, smallInt H (A.mulVec v i)) →
        ∀ j, smallInt (height (Fintype.card I) H) ((d : K) * v j) := by
  obtain ⟨d,hd,le⟩ := det_small A H h
  refine ⟨d,fun z => det.ne_zero (by rw [← hd,z,Int.cast_zero]),le,?_⟩
  intro v hv j
  have E : A.cramer (A.mulVec v) = A.det • v := by
    rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rw [hd,← smul_eq_mul,← Pi.smul_apply,← E,cramer_apply]
  apply det_small
  intro i k
  by_cases eq : k = j
  · subst k; simpa using hv i
  simpa [Matrix.updateCol_ne eq] using h i k
end I6B
