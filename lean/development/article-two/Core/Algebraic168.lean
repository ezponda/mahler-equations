import Core.Relation168
namespace II168
open Polynomial
variable {Ω E J : Type} [Field Ω] [Field E] [Fintype J] [IsAlgClosed Ω]
    {l : ℕ} [Fact l.Prime] [CharP Ω l] [CharP E l] [Algebra (ZMod l) Ω]
theorem extract (ι : Ω →+* E) (P : Polynomial Ω) (lin : P.coeff 1 ≠ 0)
    (add : ∀ a b, P.eval (a+b) = P.eval a + P.eval b)
    (x : J → E) (γ : J → ZMod l) (b : Ω)
    (h : ∑ j, (Polynomial.C (algebraMap (ZMod l) Ω (γ j))*P).eval₂ ι (x j) = ι b) :
    ∃ z : Ω, ∑ j, ι (algebraMap (ZMod l) Ω (γ j)) * x j = ι z := by
  let e := ι.comp (algebraMap (ZMod l) Ω)
  let y := ∑ j, e (γ j) * x j
  have E' : P.eval₂ ι y = ι b := by
    simp only [eval₂_mul,eval₂_C] at h
    simp only [eval₂_eq_sum,Polynomial.sum_def,Finset.mul_sum] at h
    rw [← h,eval₂_eq_sum,Polynomial.sum_def,Finset.sum_comm (s:=Finset.univ)]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨k,rfl⟩ := II129.powers l P add hn
    have H : y^(l^k) = ∑ j, e (γ j) * (x j)^(l^k) := by
      unfold y
      rw [← iterateFrobenius_def,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [iterateFrobenius_def,mul_pow,← map_pow]
      have g : (γ j)^(l^k) = γ j := by
        clear hn
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
      rw [g]
    rw [H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_left_comm _ _ _
  have nz : P - C b ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,coeff_C] at lin
    simp at lin
  have root : ((P - C b).map ι).IsRoot y := by
    rw [IsRoot.def,eval_map,eval₂_sub,eval₂_C,E',sub_self]
  obtain ⟨z,hz⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot nz root
  exact ⟨z,hz.symm⟩
end II168
