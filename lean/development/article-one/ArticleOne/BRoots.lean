import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import ArticleOne.BAffine
import Mathlib.FieldTheory.IsAlgClosed.Basic
noncomputable section
namespace I6B
open ArticleI Polynomial
open scoped Classical
variable {m : ℕ} {α : K}

theorem roots_card (hm : 0 < m) (ha : α ≠ 0) :
    (nthRootsFinset m α).card = m := by
  have sep := separable_X_pow_sub_C α (show (m : K) ≠ 0 by exact_mod_cast hm.ne') ha
  let _ : IsAlgClosed K := show IsAlgClosed (algebraicClosure ℚ ℂ) from IsAlgClosure.isAlgClosed ℚ
  have spl := IsAlgClosed.splits (X^m - C α)
  rw [nthRootsFinset,nthRoots]
  let _ := Classical.decEq K
  refine (Multiset.toFinset_card_of_nodup (nodup_roots sep)).trans ?_
  rw [
    ← spl.natDegree_eq_card_roots,natDegree_X_pow_sub_C]

theorem root_test (hm : 0 < m) (ha : α ≠ 0) (P : Polynomial K)
    (deg : P.natDegree < m) (z : ∀ r : K, r^m = α → P.eval r = 0) : P = 0 := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := id) (nthRootsFinset m α)
  · exact fun _ _ _ _ h => h
  · rw [roots_card hm ha]; exact P.degree_le_natDegree.trans_lt (by exact_mod_cast deg)
  · simp [roots_card hm ha]
  intro i hi
  rw [eval_zero]
  exact z i ((mem_nthRootsFinset hm α).mp hi)

theorem root_disc (hm : 0 < m) (ha : InDisc α) {r : K} (h : r^m = α) :
    InDisc r := by
  constructor
  · intro z
    apply ha.1
    rw [← h,z,zero_pow hm.ne']
  by_contra! bad
  have H := ha.2
  rw [← h,map_pow,norm_pow] at H
  exact H.not_ge (one_le_pow₀ bad)

theorem q_nonzero (ha : InDisc α) {L : ℕ} (p : 0 < L) :
    (1 : K) - α^L ≠ 0 := by
  intro z
  have h := congrArg (fun x => ‖embed x‖) (sub_eq_zero.mp z)
  simp only [map_one,norm_one,map_pow,norm_pow] at h
  exact (pow_lt_one₀ (norm_nonneg _) ha.2 p.ne').ne h.symm
end I6B
