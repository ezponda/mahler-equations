import Blocks
import Exact.Pascal

/-! The invertible companion action attached to a scalar ray equation. -/
namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

variable {M : Type} [AddCommGroup M] [Module K M]

private noncomputable def rayCompanionMap {n : ℕ} (a : Fin (n+1) → K)
    (x : Fin (n+1) → M) : Fin (n+1) → M :=
  Fin.cases (∑ i, a i • x i) (fun i => x i.castSucc)

private noncomputable def rayCompanionInverse {n : ℕ} (a : Fin (n+1) → K)
    (y : Fin (n+1) → M) : Fin (n+1) → M :=
  Fin.lastCases ((a (Fin.last n))⁻¹ • (y 0 - ∑ i : Fin n, a i.castSucc • y i.succ))
    (fun i => y i.succ)

/-- The last coefficient is the only one that must be inverted. -/
noncomputable def rayCompanion {n : ℕ} (a : Fin (n+1) → K) (unit : a (Fin.last n) ≠ 0) :
    (Fin (n+1) → M) ≃ₗ[K] (Fin (n+1) → M) where
  toFun := rayCompanionMap a
  invFun := rayCompanionInverse a
  left_inv x := by
    funext j
    refine Fin.lastCases ?_ (fun _ => ?_) j
    · simp [rayCompanionMap,rayCompanionInverse,Fin.sum_univ_castSucc,smul_smul,unit]
    · simp [rayCompanionMap,rayCompanionInverse]
  right_inv y := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [rayCompanionMap,rayCompanionInverse,Fin.sum_univ_castSucc,smul_smul,unit]
    · simp [rayCompanionMap,rayCompanionInverse]
  map_add' x y := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [rayCompanionMap,smul_add,sum_add_distrib]
    · simp [rayCompanionMap]
  map_smul' k x := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [rayCompanionMap,smul_smul,mul_comm,Finset.smul_sum]
    · simp [rayCompanionMap]

/-- At the actual operator powers a scalar ray equation gives the
inhomogeneous companion system, with coefficients in the original field. -/
theorem rayCompanionSystem (q n : ℕ) (hq : q ≠ 0) (u : Series)
    (D : Polynomial K) (unit : D.coeff 0 = 1) (degree : D.natDegree = n+1)
    (R : Series) (equation : (∑ i ∈ D.support, D.coeff i • V (q^i) u) = R) :
    let a : Fin (n+1) → K := fun i => -D.coeff (i.val+1)
    let x : Fin (n+1) → Series := fun i => V (q^i.val) u
    ∃ nz : a (Fin.last n) ≠ 0,
      x = Fin.cases R (fun _ => 0) + rayCompanion a nz (fun i => V q (x i)) := by
  dsimp only
  have hn : D.coeff (n+1) ≠ 0 := by
    rw [← degree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun z => by simp [z] at degree)
  refine ⟨neg_ne_zero.mpr hn,?_⟩
  have split : (∑ i : Fin (n+2), D.coeff i.val • V (q^i.val) u) = R := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => D.coeff j • V (q^j) u),← equation]
    symm
    apply sum_subset
    · intro i hi
      have le := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
      rw [degree] at le
      exact mem_range.mpr (Nat.lt_succ_of_le le)
    · intro i _ hi
      simp [Polynomial.notMem_support_iff.mp hi]
  rw [Fin.sum_univ_succ] at split
  simp only [Fin.val_zero,unit,one_smul,pow_zero,Vone] at split
  have shift (i : Fin (n+1)) : V q (V (q^i.val) u) = V (q^(i.val+1)) u := by
    rw [Vcompose hq (pow_ne_zero _ hq),pow_succ']
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change V (q^0) u = R + ∑ i : Fin (n+1), (-D.coeff (i.val+1)) • V q (V (q^i.val) u)
    simp only [shift,neg_smul,pow_zero,Vone]
    rw [sum_neg_distrib]
    rw [← split]
    simp only [Fin.val_succ]
    simp
  · change V (q^(i.val+1)) u = 0 + V q (V (q^i.val) u)
    rw [zero_add]
    exact (shift i.castSucc).symm

end ArticleI.Manuscript
