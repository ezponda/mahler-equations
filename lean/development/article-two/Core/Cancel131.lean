import Core.Linear130
namespace II131
open Polynomial
variable {K : Type} [Field K] [Infinite K]
def AdditiveEval (P : K[X]) := ∀ a b, P.eval (a+b) = P.eval a + P.eval b
omit [Infinite K] in
theorem cancel (P Q : K[X]) (pos : 0 < P.natDegree) (le : Q.natDegree ≤ P.natDegree) :
    ∃ c : K, (Q - C c * P).natDegree < P.natDegree := by
  have hn : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt pos)
  let c := Q.coeff P.natDegree / P.leadingCoeff
  refine ⟨c,?_⟩
  have eq : (Q - C c * P).coeff P.natDegree = 0 := by
    rw [coeff_sub,coeff_C_mul,coeff_natDegree,div_mul_cancel₀ _ hn,sub_self]
  have b := natDegree_sub_le_of_le le (natDegree_C_mul_le c P)
  rw [max_self] at b
  apply lt_of_le_of_ne b
  intro e
  have z : Q - C c * P = 0 := leadingCoeff_eq_zero.mp (by rw [← coeff_natDegree,e,eq])
  rw [z,natDegree_zero] at e
  omega
theorem twice (p : ℕ) [hp : Fact p.Prime] [CharP K p] (P Q : K[X])
    (a : AdditiveEval P) (b : AdditiveEval Q)
    (pos : 0 < P.natDegree) (le : Q.natDegree ≤ p * P.natDegree) :
    ∃ u v : K, (Q - C v * P^p - C u * P).natDegree < P.natDegree := by
  have deg := natDegree_pow P p
  obtain ⟨v,hv⟩ := cancel (P^p) Q (deg.symm ▸ Nat.mul_pos hp.out.pos pos) (deg.symm ▸ le)
  let T := Q - C v * P^p
  have t : AdditiveEval T := by
    intro x y
    simp only [T,eval_sub,eval_mul,eval_C,eval_pow,a x y,b x y,add_pow_char]
    ring
  have bound : T.natDegree ≤ P.natDegree := by
    by_contra! e
    obtain ⟨i,hi⟩ := II129.powers p P a (natDegree_mem_support_of_nonzero (ne_zero_of_natDegree_gt pos))
    obtain ⟨j,hj⟩ := II129.powers p T t (natDegree_mem_support_of_nonzero (ne_zero_of_natDegree_gt (pos.trans e)))
    have ij := (pow_lt_pow_iff_right₀ hp.out.one_lt).mp (hi ▸ hj ▸ e : p^i < p^j)
    change T.natDegree < _ at hv
    rw [deg,hi,hj,← pow_succ'] at hv
    exact (not_lt_of_ge (Nat.pow_le_pow_right hp.out.pos ij)) hv
  obtain ⟨u,hu⟩ := cancel P T pos bound
  exact ⟨u,v,hu⟩
theorem lines (p : ℕ) [hp : Fact p.Prime] [CharP K p] (P Q : K[X])
    (a : AdditiveEval P) (b : AdditiveEval Q)
    (pos : 0 < P.natDegree) (le : Q.natDegree ≤ p * P.natDegree) :
    ∃ u v : K, ∀ x y : K, P + C x ∣ Q + C y → y = u*x + v*x^p := by
  obtain ⟨u,v,h⟩ := twice p P Q a b pos le
  refine ⟨u,v,fun x y e => ?_⟩
  let R := Q + C y - C v * (P + C x)^p - C u * (P + C x)
  have dvd : P + C x ∣ R := dvd_sub
    (dvd_sub e (dvd_mul_of_dvd_right (dvd_pow_self _ hp.out.ne_zero) _)) (dvd_mul_left _ _)
  have z : R = 0 := by
    by_contra hn
    have d := natDegree_le_of_dvd dvd hn
    rw [natDegree_add_C] at d
    have r : R = Q - C v * P^p - C u * P + C (y - v*x^p - u*x) := by
      unfold R
      rw [add_pow_char,map_sub,map_sub,map_mul,map_mul,map_pow]
      ring
    rw [r,natDegree_add_C] at d
    exact (not_lt_of_ge d) h
  have E := congrArg (eval 0) z
  have zero {U : K[X]} (f : AdditiveEval U) : U.eval 0 = 0 := by
    have e0 := f 0 0
    rw [zero_add] at e0
    exact add_left_cancel (show U.eval 0 + U.eval 0 = U.eval 0 + 0 by rw [← e0,add_zero])
  simp only [R,eval_sub,eval_add,eval_C,eval_mul,eval_pow,eval_zero,zero a,zero b,zero_add] at E
  linear_combination E
