import Core.Fraction171
namespace II171
open Polynomial II105 II106 II131 II140 II150 II155
variable {C : Type} [Field C] [IsAlgClosed C] {l q : ℕ} [hp : Fact l.Prime]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l]
    {I : Type} {G : I → Type}

omit [CharP C l] [CharP (O C) l] in
include hp in
private theorem torsion (w : Setup C q) (x : O C) (hx : x ≠ 0) (fix : w.σ x = x) :
    ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  obtain ⟨c,rfl⟩ := w.fixed 1 (by decide) x (by rw [pow_one];exact fix)
  let S := Algebra.adjoin (ZMod l) ({c} : Set C)
  have : Module.Finite (ZMod l) S := Algebra.finite_adjoin_simple_of_isIntegral
    (show IsIntegral (ZMod l) c from (Algebra.IsAlgebraic.isAlgebraic c).isIntegral)
  have : Finite S := Module.finite_of_finite (ZMod l)
  let a : S := ⟨c,Algebra.subset_adjoin (Set.mem_singleton c)⟩
  obtain ⟨m,n,hmn,e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => a^n)
    (fun _ => Set.mem_univ _)
  have E := congrArg (fun y : S => con C y.val) e
  simp only [Subalgebra.coe_pow,map_pow] at E
  refine ⟨n-m,by omega,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m hx)
  rw [← pow_add,Nat.add_sub_of_le hmn.le,mul_one]
  exact E.symm

omit [IsAlgClosed C] [CharP C l] [CharP (O C) l] [Algebra.IsAlgebraic (ZMod l) C] in
private theorem primeScalar (w : Setup C q) (x : O C) (h : x^l = x) :
    ∃ γ : ZMod l, w.world.c (algebraMap (ZMod l) C γ) = x := by
  let i := w.world.c.comp (algebraMap (ZMod l) C)
  have s : (X^l-X : Polynomial (ZMod l)).Splits := by
    simpa [ZMod.card] using FiniteField.splits_X_pow_card_sub_X (K := ZMod l) l
  have nz : (X^l-X : Polynomial (ZMod l)) ≠ 0 := by
    intro e
    have H := congrArg natDegree (sub_eq_zero.mp e)
    rw [natDegree_X_pow,natDegree_X] at H
    exact hp.out.ne_one H
  exact s.mem_range_of_isRoot nz (i := i) (x := x) (by simp [Polynomial.IsRoot,h])

open II143 II144
theorem lemma36 (w : Setup C q) {a b : O C} (ha : a ≠ 0) (hb : b ≠ 0)
    (k1 : Test w.σ a) {P Q : Polynomial (O C)} (pa : AdditiveEval P) (qa : AdditiveEval Q)
    (pn : P ≠ 0) (qn : Q ≠ 0) (eq : Commutes w.σ (block l a b) P Q) :
    ∃ γ : ZMod l, γ ≠ 0 ∧ Q = P.comp (Polynomial.C (w.world.c (algebraMap (ZMod l) C γ)) * X) := by
  obtain ⟨c,cn,cp,_,e⟩ := fraction pa qa pn qn eq ha hb k1 (torsion (l:=l) w) (II168.resonance w)
  obtain ⟨γ,h⟩ := primeScalar w c cp
  exact ⟨γ,fun z => cn (by rw [← h,z,map_zero,map_zero]),by rw [h,scale l pa cp,comp_X,e]⟩
end II171
