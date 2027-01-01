import ArticleOne.BRotate
noncomputable section
namespace I6B
open ArticleI Polynomial
variable {k : ℕ}

theorem nodes (v : Fin (k+1) → K) (inj : Function.Injective v) (a : Fin k → K)
    (h : ∀ i, ∑ j : Fin k, ((v i)^(j.val+1)-1)*a j = 0) : ∀ j, a j = 0 := by
  let P := ∑ j : Fin k, (C (a j)*X^(j.val+1) - C (a j))
  have D : P.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      exact i.isLt
    simp
  have E : P = 0 := by
    apply eq_of_degrees_lt_of_eval_index_eq (v := v) Finset.univ inj.injOn
    · apply degree_le_natDegree.trans_lt
      rw [Finset.card_univ,Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le D
    · simp
    intro i _
    unfold P
    rw [eval_finsetSum,eval_zero,← h i]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    ring
  intro j
  have H := congrArg (fun p : Polynomial K => p.coeff (j.val+1)) E
  change P.coeff (j.val+1) = _ at H
  unfold P at H
  rw [finsetSum_coeff] at H
  simpa [coeff_C_mul_X_pow,coeff_C,Fin.ext_iff.symm] using H

theorem node_injective {z : K} {q r n : ℕ} (nz : z ≠ 0)
    (root : IsPrimitiveRoot (z^r) q) (size : k+1 ≤ q) :
    Function.Injective (fun i : Fin (k+1) => z^(n+r*i.val)) := by
  intro i j eq
  dsimp only at eq
  rw [pow_add,pow_add,pow_mul,pow_mul] at eq
  exact Fin.ext (root.pow_inj (i.isLt.trans_le size) (j.isLt.trans_le size)
    (mul_left_cancel₀ (pow_ne_zero n nz) eq))

theorem step_root {g e M N B l : ℕ} {z : K} (gp : 0 < g) (E : M = g^e*N)
    (co : g.Coprime N) (p : IsPrimitiveRoot z (g^(e+(B+l)))) :
    IsPrimitiveRoot (z^(M*g^B)) (g^l) := by
  rw [E,show g^e*N*g^B = g^(e+B)*N by rw [pow_add]; ring,pow_mul]
  exact (IsPrimitiveRoot.pow (pow_pos gp _) p
    (by rw [← pow_add,add_assoc])).pow_of_coprime N (co.symm.pow_right _)
end I6B
