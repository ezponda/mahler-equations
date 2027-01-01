import Core.Inter132
namespace II133
open Polynomial II129
variable {K I : Type} [Field K] [Fintype I]
theorem slope (P Q : K[X]) (h : Q.eval 0 = 0) :
    (P.comp Q).coeff 1 = Q.coeff 1 * P.coeff 1 := by
  have e (F : K[X]) : F.derivative.eval 0 = F.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [← e,derivative_comp,eval_mul,eval_comp,h,e,e]
theorem degree (P : I → K[X]) (L : I → K[X]) (p d : ℕ)
    (a : ∀ i, (P i).natDegree ≤ d) (b : ∀ i, (L i).natDegree ≤ p) :
    (∑ i, (P i).comp (L i)).natDegree ≤ p*d := by
  rw [mul_comm]
  generalize (Finset.univ : Finset I) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (natDegree_add_le ..).trans
    exact max_le (natDegree_comp_le.trans (Nat.mul_le_mul (a i) (b i))) ih
theorem pivot (P : I → K[X]) (L : I → I → K[X])
    (zero : ∀ i j, (L i j).eval 0 = 0)
    (inv : Function.Injective (fun c : I → K => fun j => ∑ i, (L i j).coeff 1 * c i))
    (lin : ∃ i, (P i).coeff 1 ≠ 0) :
    ∃ j, (∑ i, (P i).comp (L i j)).coeff 1 ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := lin
  apply hi
  suffices (fun i => (P i).coeff 1) = (0 : I → K) from congrFun this i
  apply inv
  funext j
  specialize h j
  simpa only [finsetSum_coeff,slope _ _ (zero _ _),Pi.zero_apply,mul_zero,Finset.sum_const_zero] using h
variable [Infinite K] [DecidableEq I]
theorem axes (Q : MvPolynomial I K) (P : I → K[X]) (L : I → I → K[X])
    (e : ∀ j t, MvPolynomial.eval (Pi.single j t) Q =
      ∑ i, (P i).eval ((L i j).eval t)) (j : I) :
    axis Q j = ∑ i, (P i).comp (L i j) := by
  apply Polynomial.funext
  intro t
  rw [axisEval,e,eval_finsetSum]
  simp only [eval_comp]
open II132
theorem compose [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {S Q : MvPolynomial I K} (a : additive S) (b : additive Q) (irr : Irreducible S)
    (ker : ∀ x, MvPolynomial.eval x S = 0 → MvPolynomial.eval x Q = 0)
    (P : I → K[X]) (L : I → I → K[X])
    (e : ∀ j t, MvPolynomial.eval (Pi.single j t) Q =
      ∑ i, (P i).eval ((L i j).eval t))
    (same : ∀ i, (axis S i).natDegree = (P i).natDegree)
    (cap : ∀ i j, (L i j).natDegree ≤ p)
    (zero : ∀ i j, (L i j).eval 0 = 0)
    (inv : Function.Injective (fun c : I → K => fun j => ∑ i, (L i j).coeff 1 * c i))
    (lin : ∃ i, (P i).coeff 1 ≠ 0) :
    ∃ u v : K, u ≠ 0 ∧ Q = MvPolynomial.C u * S + MvPolynomial.C v * S^p := by
  obtain ⟨i,hi⟩ := lin
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => (P j).natDegree)
    ⟨i,Finset.mem_univ _⟩
  apply intertwine p a b irr ker j
  · rw [same]
    exact (le_natDegree_of_ne_zero hi).trans (hj i (Finset.mem_univ _))
  · rw [axes Q P L e,same]
    exact degree P _ _ _ (fun k => hj k (Finset.mem_univ _)) (fun k => cap k j)
  · obtain ⟨k,hk⟩ := pivot P L zero inv ⟨i,hi⟩
    exact ⟨k,by rw [axes Q P L e]; exact hk⟩
omit [Infinite K] [DecidableEq I] in
theorem triangular [LinearOrder I] (L : I → I → K[X])
    (lo : ∀ i j, i < j → (L i j).coeff 1 = 0)
    (diag : ∀ i, (L i i).coeff 1 ≠ 0) :
    Function.Injective (fun c : I → K => fun j => ∑ i, (L i j).coeff 1 * c i) := by
  classical
  intro c d h
  by_contra e
  have t : (Finset.univ.filter fun i => c i ≠ d i).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ id t
  have a := sub_eq_zero.mpr (congrFun h j)
  dsimp only at a
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j] at a
  · exact (Finset.mem_filter.mp hj).2 (mul_left_cancel₀ (diag j) (sub_eq_zero.mp a))
  · intro i hi ne
    rcases lt_or_gt_of_ne ne with l|l
    · simp [lo i j l]
    · have eq : c i = d i := by
        by_contra b
        exact (not_le_of_gt l) (hmax i (Finset.mem_filter.mpr ⟨hi,b⟩))
      rw [eq,sub_self]
  · simp
