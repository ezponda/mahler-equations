import Core.Resonance168
import Core.Rigid145
import Core.Exclude141
import Mathlib.FieldTheory.Finite.GaloisField
namespace II168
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

theorem compareBlocks (t : Data l q I G) (w : Setup C q) (loc : Local21 t w.world)
    {i k : I} {m n : ℕ} (hm : valid l q m) (hn : valid l q n)
    {P Q : Polynomial (O C)} {u v : O C} (ap : AdditiveEval P) (aq : AdditiveEval Q)
    (hp1 : P.coeff 1 ≠ 0) (qn : Q ≠ 0)
    (e : P.comp (block l (weightAt w.world m (t.A i)) (weightAt w.world m (t.B i))) =
      (block l u v).comp (P.map w.σ.toRingHom))
    (f : Q.comp (block l (weightAt w.world n (t.A k)) (weightAt w.world n (t.B k))) =
      (block l u v).comp (Q.map w.σ.toRingHom)) :
    i = k ∧ m = n ∧ ∃ γ : ZMod l, γ ≠ 0 ∧ Q = Polynomial.C (w.world.c (algebraMap (ZMod l) C γ)) * P := by
  let z := Q.support.min' (support_nonempty.mpr qn)
  have hz : z ∈ Q.support := Finset.min'_mem _ _
  have nz := mem_support_iff.mp hz
  have pos : 0 < z := by
    obtain ⟨r,hr⟩ := II129.powers l Q aq hz
    rw [hr]; exact pow_pos hp.out.pos _
  have low (j : ℕ) (hj : j < z) : Q.coeff j = 0 := by
    by_contra h
    exact hj.not_ge (Finset.min'_le _ _ (mem_support_iff.mpr h))
  have lp : ∀ j < 1, P.coeff j = 0 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa [coeff_zero_eq_eval_zero] using ap 0 0
  have ep := II140.first (p := l) P 0 w.σ (weightAt w.world m (t.A i))
    (weightAt w.world m (t.B i)) 0 u v ap (by simpa using e) 1 (by decide) lp
  have eq := II140.first (p := l) Q 0 w.σ (weightAt w.world n (t.A k))
    (weightAt w.world n (t.B k)) 0 u v aq (by simpa using f) z pos low
  simp only [coeff_zero,zero_mul,add_zero] at ep eq
  have rat := II141.ratio w.σ (loc.2.1 k n hn).1 hp1 nz ep eq
  obtain ⟨ez,E⟩ := loc.2.2.1 i m k n hm hn _ (div_ne_zero hp1 nz) 1 one_ne_zero 1 z
    (by rw [map_one w.world.c,one_mul]; exact rat)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (E (by decide))
  have hq1 : Q.coeff 1 ≠ 0 := by rw [ez];exact nz
  have test : II144.Test w.σ (weightAt w.world m (t.A i)) := by
    intro a ha r s h
    exact (loc.2.2.1 i m i m hm hm _ ha 1 one_ne_zero r s (by rw [map_one w.world.c,one_mul];exact h)).1
  have target : AdditiveEval (block l u v) := by
    intro a b
    simp [block,add_pow_char];ring
  obtain ⟨c,hc,cp,_,E⟩ := II145.rigid (σ := w.σ) (p := l) ⟨target,ap,aq,hp1,hq1,e,f⟩
    (loc.2.1 i m hm).1 (loc.2.1 i m hm).2.1 test (torsion (l := l) w) (resonance w)
  obtain ⟨γ,hγ⟩ := primeScalar w c cp
  exact ⟨rfl,rfl,γ,fun h => hc (by rw [← hγ,h,map_zero,map_zero]),by rw [hγ,E]⟩

end II168
