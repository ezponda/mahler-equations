import Core.Tri121
import Mathlib.Algebra.MvPolynomial.CommRing
noncomputable section
namespace II127
open MvPolynomial
variable {K I : Type} [Field K]
def tr (x : I → K) : MvPolynomial I K →ₐ[K] MvPolynomial I K := aeval (fun i => X i + C (x i) : I → MvPolynomial I K)
theorem mono (x : I → K) (m : I →₀ ℕ) (a : K) :
    let P := monomial m a
    tr x P = P ∨ (tr x P - P).totalDegree < P.totalDegree := by
  apply induction_on_monomial (motive := fun P : MvPolynomial I K =>
    tr x P = P ∨ (tr x P - P).totalDegree < P.totalDegree)
  · intro b; left; simp [tr]
  intro P i h
  by_cases e : P = 0
  · left; simp [e]
  right
  have E : tr x (P * X i) - P * X i =
      (tr x P - P) * (X i + C (x i)) + P * C (x i) := by
    rw [map_mul,show tr x (X i) = X i + C (x i) from aeval_X _ _]
    ring
  rw [E,totalDegree_mul_of_isDomain e (X_ne_zero i),totalDegree_X]
  apply lt_of_le_of_lt (totalDegree_add ..)
  apply max_lt
  · rcases h with h|h
    · simp [h]
    apply lt_of_le_of_lt (totalDegree_mul ..)
    have l := totalDegree_add (X i) (C (x i))
    rw [totalDegree_X,totalDegree_C] at l
    omega
  · apply lt_of_le_of_lt (totalDegree_mul ..)
    simp
theorem drop (x : I → K) (P : MvPolynomial I K) (h : 0 < P.totalDegree) :
    (tr x P - P).totalDegree < P.totalDegree := by
  have E : tr x P - P = ∑ m ∈ P.support,
      (tr x (monomial m (P.coeff m)) - monomial m (P.coeff m)) := by
    rw [Finset.sum_sub_distrib,← map_sum,support_sum_monomial_coeff]
  rw [E]
  apply Nat.lt_of_le_pred h
  apply totalDegree_finsetSum_le
  intro m hm
  rcases mono x m (P.coeff m) with l|l
  · simp [l]
  rw [totalDegree_monomial _ (mem_support_iff.mp hm)] at l
  exact Nat.le_pred_of_lt (l.trans_le (le_totalDegree hm))
theorem evalTr (x y : I → K) (P : MvPolynomial I K) :
    eval y (tr x P) = eval (y+x) P := by
  induction P using induction_on with
  | C a => simp [tr]
  | add P Q a b => simp [a,b]
  | mul_X P i a =>
    rw [map_mul,map_mul,a,map_mul,show tr x (X i) = X i + C (x i) from aeval_X _ _]
    simp
theorem minimal (H : AddSubgroup (I → K)) (P : MvPolynomial I K)
    (pos : 0 < P.totalDegree) (zero : ∀ x ∈ H, eval x P = 0)
    (least : ∀ Q : MvPolynomial I K, (∀ x ∈ H, eval x Q = 0) →
      Q.totalDegree < P.totalDegree → Q = 0) (x : I → K) :
    tr x P - P = C (eval x P) := by
  have inv (y) (hy : y ∈ H) : tr y P = P := by
    apply sub_eq_zero.mp
    apply least _ _ (drop y P pos)
    intro z hz
    rw [map_sub,evalTr,zero _ (H.add_mem hz hy),zero _ hz,sub_self]
  apply sub_eq_zero.mp
  apply least
  · intro y hy
    rw [map_sub,map_sub,eval_C,evalTr,add_comm y x,← evalTr,inv y hy,zero _ hy,sub_zero,sub_self]
  · exact (totalDegree_sub_C_le ..).trans_lt (drop x P pos)
theorem separate [Fintype I] [DecidableEq I] (P : MvPolynomial I K)
    (h : ∀ x, tr x P - P = C (eval x P)) (x : I → K) :
    eval x P = ∑ i, eval (Pi.single i (x i)) P := by
  have add (a b : I → K) : eval (a+b) P = eval a P + eval b P := by
    rw [← evalTr,sub_eq_iff_eq_add'.mp (h b),map_add,eval_C]
  let F : (I → K) →+ K := {
    toFun := fun a => eval a P
    map_zero' := by
      have u := add 0 0
      rw [zero_add] at u
      exact (add_left_cancel (show eval 0 P + 0 = eval 0 P + eval 0 P by rw [add_zero]; exact u)).symm
    map_add' := add }
  have e : ∑ i, Pi.single i (x i) = x := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  exact (congrArg F e.symm).trans (map_sum F _ _)
