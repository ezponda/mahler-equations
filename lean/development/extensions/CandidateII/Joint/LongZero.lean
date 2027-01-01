import CandidateII.Joint.LongScalar
import Core.Terminal168
import Core.Rigid168
import Core.Common168
import Core.Combination168
import Core.Family168
import Core.Generic168
import Core.ScalarPoint168
import Core.Return168

/-!
# Level zero: the scalar coordinates, under the longer test

These declarations repeat declarations of the stable library, under the same names in the namespace
`CandidateII.Joint.Long`, with a weaker hypothesis. Originals:

* `Core.Terminal168`: `II168.terminal`.
* `Core.Rigid168`: `II168.compareBlocks`.
* `Core.Common168`: `II168.common`.
* `Core.Combination168`: `II168.combination`.
* `Core.Family168`: `II168.family`.
* `Core.Generic168`: `II168.generic`.
* `Core.ScalarPoint168`: `II168.mixDen`, `II168.anyGeneric`, `II168.genericZero`.
* `Core.Return168`: `II168.genericLayerZero`.

Difference: `Long.LocalChain long` (see `LongDefs`) replaces `II150.Local21`, and `Long.NonzeroWeights` replaces
`II106.tests`. The parameter `long` says that a chain has more than one position. The only changed
argument is in `II168.terminal`, which calls `exclude_long` where the original calls `II141.exclude`.
Written by a script from the stable sources. The originals follow: `II150.Local21` implies `Long.LocalChain long`
for every `long` (`Long.localChain_of_local21`), and `LongOriginals` derives the last original of each module.
-/

set_option autoImplicit false

noncomputable section

/-! From `II168` (`Terminal168`). -/
section
open II168 II106 II150 II131 II140 Polynomial Finset
namespace CandidateII.Joint.Long.II168
open scoped Classical
variable {J Ω : Type} [Field Ω] [Fintype J] {l n : ℕ} [hp : Fact l.Prime]

private theorem axes (A B D : J → Ω) (R : J × Fin n → Polynomial Ω)
    (add : ∀ i, AdditiveEval (R i)) (σ : Ω ≃+* Ω) (lam mu : Ω)
    (law : ∀ y, ∑ i, (R i).eval (lines l A B D n y i) =
      lam * (∑ i, ((R i).map σ.toRingHom).eval (y i)) +
      mu * (∑ i, ((R i).map σ.toRingHom).eval (y i))^l)
    (i : J × Fin n) (x : Ω) :
    (R i).eval (A i.1*x+B i.1*x^l) +
    (if h : i.2.val+1 < n then (R (i.1,⟨i.2.val+1,h⟩)).eval (D i.1*x) else 0) =
    lam * ((R i).map σ.toRingHom).eval x + mu * ((R i).map σ.toRingHom).eval x ^ l := by
  have zero (u) : (R u).eval 0 = 0 := by
    have e := add u 0 0
    rw [add_zero] at e
    exact (add_left_cancel (show (R u).eval 0 + (R u).eval 0 = (R u).eval 0 + 0 by rw [← e,add_zero]))
  have zm (u) : ((R u).map σ.toRingHom).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,zero,map_zero]
  let y := (Pi.single i x : J × Fin n → Ω)
  have ys : y i = x := by simp [y]
  have yn (u) (h : u ≠ i) : y u = 0 := Pi.single_eq_of_ne h _
  have rhs : ∑ u, ((R u).map σ.toRingHom).eval (y u) = ((R i).map σ.toRingHom).eval x := by
    rw [sum_eq_single_of_mem i (mem_univ i),ys]
    intro u _ h
    rw [yn u h,zm]
  have first : ∑ u, (R u).eval (A u.1*y u+B u.1*(y u)^l) = (R i).eval (A i.1*x+B i.1*x^l) := by
    rw [sum_eq_single_of_mem i (mem_univ i),ys]
    intro u _ h
    rw [yn u h,zero_pow hp.out.ne_zero,mul_zero,mul_zero,add_zero,zero]
  let extra (u : J × Fin n) := (R u).eval (if h : 0 < u.2.val then
    D u.1 * y (u.1,⟨u.2.val-1,by omega⟩) else 0)
  have other (u : J × Fin n) (h : extra u ≠ 0) :
      u.1 = i.1 ∧ u.2.val = i.2.val+1 := by
    unfold extra at h
    split at h
    · rename_i hu
      have e : (u.1,⟨u.2.val-1,by omega⟩) = i := by
        by_contra he
        rw [yn _ he,mul_zero,zero] at h
        contradiction
      have eu := congrArg (fun z : J × Fin n => z.2.val) e
      have ef := congrArg Prod.fst e
      exact ⟨ef,by dsimp only at eu; omega⟩
    exact (h (zero _)).elim
  have second : ∑ u, extra u =
      if h : i.2.val+1 < n then (R (i.1,⟨i.2.val+1,h⟩)).eval (D i.1*x) else 0 := by
    split
    · rename_i hi
      let v : J × Fin n := (i.1,⟨i.2.val+1,hi⟩)
      rw [sum_eq_single_of_mem v (mem_univ v)]
      · simp [extra,v,y]
      intro u _ h
      by_contra e
      exact h (Prod.ext (other u e).1 (Fin.ext (other u e).2))
    apply sum_eq_zero
    intro u _
    by_contra e
    have he := (other u e).2
    omega
  have z := law y
  rw [rhs] at z
  rw [← first,← second,← sum_add_distrib,← z]
  exact sum_congr rfl fun u _ => (add u _ _).symm

variable {C E I : Type} [Field C] [Field E] [IsAlgClosed Ω] [CharP Ω l]
    {q : ℕ} {G : I → Type} {t : Data l q I G}
theorem terminal {n : ℕ} (w : World C Ω E) (loc : LocalChain (1 < n) t w) (c : J → I) (m : J → ℕ)
    (hm : ∀ i, valid l q (m i)) (R : J × Fin n → Polynomial Ω)
    (add : ∀ i, AdditiveEval (R i)) (lam mu : Ω) :
    let A := fun i => weightAt w (m i) (t.A (c i))
    let B := fun i => weightAt w (m i) (t.B (c i))
    let D := fun i => weightAt w (m i) (t.D (c i))
    (∀ y, ∑ i, (R i).eval (lines l A B D n y i) =
      lam * (∑ i, ((R i).map w.σ.toRingHom).eval (y i)) +
      mu * (∑ i, ((R i).map w.σ.toRingHom).eval (y i))^l) →
    (∀ i, 0 < i.2.val → R i = 0) ∧ ∀ i,
      (R i).comp (block l (A i.1) (B i.1)) = (block l lam mu).comp ((R i).map w.σ.toRingHom) := by
  intro A B D law
  have E := axes A B D R add w.σ lam mu law
  have alone (i : J × Fin n)
      (no : ∀ h : i.2.val+1 < n, R (i.1,⟨i.2.val+1,h⟩) = 0) :
      (R i).comp (block l (A i.1) (B i.1)) = (block l lam mu).comp ((R i).map w.σ.toRingHom) := by
    apply Polynomial.funext
    intro x
    have e := E i x
    split at e
    · rename_i h
      rw [no h,eval_zero] at e
      simpa [block,eval_comp] using e
    simpa [block,eval_comp] using e
  have z (i : J × Fin n) (pos : 0 < i.2.val) : R i = 0 := by
    induction i using WellFounded.induction (measure (fun i : J × Fin n => n - i.2.val)).wf with
    | h i ih =>
      have ei := alone i (by
        intro h
        apply ih
        · change n - (i.2.val+1) < n - i.2.val
          omega
        · exact Nat.succ_pos _)
      let j : J × Fin n := (i.1,⟨i.2.val-1,by omega⟩)
      apply exclude_long (p:=l) (R i) (R j) w.σ (A i.1) (B i.1) (D i.1) lam mu
        (loc.2.1 _ _ (hm i.1)).1 _ ((loc.2.2.2 _ _ (hm i.1)).1 (by have := i.2.isLt; omega)) (add i) (add j) ei
      · apply Polynomial.funext
        intro x
        have h : j.2.val+1 < n := by dsimp [j]; omega
        have he : (j.1,⟨j.2.val+1,h⟩) = i := Prod.ext rfl (Fin.ext (Nat.sub_add_cancel pos))
        have e := E j x
        rw [dite_eq_left h,he] at e
        simpa [block,eval_comp,j] using e
      intro f hf a b e
      exact (loc.2.2.1 (c i.1) _ (c i.1) _ (hm i.1) (hm i.1) f hf 1 one_ne_zero a b
        (by rw [map_one,one_mul]; exact e)).1
  exact ⟨z,fun i => alone i fun _ => z _ (Nat.succ_pos _)⟩

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`Rigid168`). -/
section
open II168 Polynomial II105 II106 II131 II140 II150 II155
namespace CandidateII.Joint.Long.II168
variable {lg : Prop}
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

theorem compareBlocks (t : Data l q I G) (w : Setup C q) (loc : LocalChain lg t w.world)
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

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`Common168`). -/
section
open II168 II106 II150 II155
namespace CandidateII.Joint.Long.II168
open scoped Classical
variable {C I J : Type} [Field C] [IsAlgClosed C] {G : I → Type}
    {l q n : ℕ} [hp : Fact l.Prime] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l] [Fintype J]
    {t : Data l q I G} (w : Setup C q) (loc : LocalChain (1 < n+1) t w.world)
    (c : J → I) (m : J → ℕ) (hm : ∀ i, valid l q (m i))

include loc hm in
theorem common (x : J × Fin (n+1) → E C)
    (h : Relation l w.world.inc w.σ x
      (lines l (coeffs w c m t.A) (coeffs w c m t.B) (coeffs w c m t.D) (n+1))) :
    ∃ (P : Polynomial (O C)) (γ : J → ZMod l) (j : J) (b : O C),
      P.coeff 1 ≠ 0 ∧ II131.AdditiveEval P ∧ γ j ≠ 0 ∧
      (∀ k, γ k ≠ 0 → c k = c j ∧ m k = m j) ∧
      ∑ k, (Polynomial.C (w.world.c (algebraMap (ZMod l) C (γ k))) * P).eval₂
        w.world.inc (x (k,0)) = w.world.inc b := by
  obtain ⟨R,add,⟨⟨j,u⟩,lin⟩,⟨b,sum⟩,lam,mu,_,law⟩ := h
  obtain ⟨zero,eq⟩ := terminal w.world loc c m hm R add lam mu law
  have E : u = 0 := by
    by_contra ne
    rw [zero (j,u) (Fin.pos_of_ne_zero ne),Polynomial.coeff_zero] at lin
    exact lin rfl
  subst u
  let P := R (j,0)
  have ex (k : J) : ∃ γ : ZMod l,
      R (k,0) = Polynomial.C (w.world.c (algebraMap (ZMod l) C γ)) * P ∧
      (γ ≠ 0 → c k = c j ∧ m k = m j) := by
    by_cases h : R (k,0) = 0
    · exact ⟨0,by simp [h]⟩
    obtain ⟨s,r,γ,_,f⟩ := compareBlocks t w loc (i:=c j) (k:=c k) (hm j) (hm k)
      (add (j,0)) (add (k,0)) lin h (eq (j,0)) (eq (k,0))
    exact ⟨γ,f,fun _ => ⟨s.symm,r.symm⟩⟩
  choose γ hg hs using ex
  refine ⟨P,γ,j,b,lin,add _,?_,hs,?_⟩
  · intro h
    have e := hg j
    rw [h,map_zero,map_zero,map_zero,zero_mul] at e
    simp [e] at lin
  · rw [Fintype.sum_prod_type] at sum
    refine Eq.trans ?_ sum
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _),← hg k]
    intro i _ ne
    rw [zero (k,i) (Fin.pos_of_ne_zero ne),Polynomial.eval₂_zero]

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`Combination168`). -/
section
open II168 II106 II150 II155
namespace CandidateII.Joint.Long.II168
variable {lg : Prop}
variable {C I : Type} [Field C] {G : I → Type} {q l : ℕ} [hp : Fact l.Prime]
    [CharP C l] [Algebra (ZMod l) C] {t : Data l q I G}

theorem combination (w : Setup C q) (loc : LocalChain lg t w.world) (c : I) (m : ℕ)
    (hm : valid l q m) {v : ℕ} (η : G c → Fin v → C)
    (ind : ∀ g, LinearIndependent (ZMod l) (η g)) (x : G c → Fin v → E C)
    (S : Finset (G c))
    (pos : ∀ g ∈ S, ∀ k, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x g k = w.world.ps y)
    (eq : ∀ g ∈ S, ∀ k, x g k =
      w.world.inc (w.world.c (η g k) * weightAt w.world m (t.p c g) /
        (1 - (w.world.x^m)^(t.a c g))^(t.b c g)) +
      w.world.inc (weightAt w.world m (t.A c)) * w.a.τ (x g k) +
      w.world.inc (weightAt w.world m (t.B c)) * (w.a.τ (x g k))^l)
    (γ : G c → Fin v → ZMod l)
    (nz : ∃ g ∈ S, ∃ k, γ g k ≠ 0) (z : O C)
    (sum : ∑ g ∈ S, ∑ k, w.world.inc (w.world.c (algebraMap (ZMod l) C (γ g k))) * x g k =
      w.world.inc z) : False := by
  let d (g : G c) (k : Fin v) := algebraMap (ZMod l) C (γ g k)
  let r (g : G c) := ∑ k, d g k * η g k
  have nr : ∃ g ∈ S, r g ≠ 0 := by
    obtain ⟨g,hg,k,hk⟩ := nz
    refine ⟨g,hg,fun h => hk ((Fintype.linearIndependent_iff.mp (ind g)) (γ g) ?_ k)⟩
    simpa only [Algebra.smul_def] using h
  apply (loc.2.2.2 c m hm).2.2 S r nr
  refine ⟨z,?_,?_⟩
  · choose! y hy ey using pos
    refine ⟨∑ g ∈ S, ∑ k, PowerSeries.C (d g k) * y g k,?_,?_⟩
    · rw [map_sum]
      apply Finset.sum_eq_zero
      intro g hg
      simp [PowerSeries.coeff_C_mul,hy g hg]
    · rw [← sum,map_sum]
      apply Finset.sum_congr rfl
      intro g hg
      simp only [map_sum,map_mul,w.world.atC,ey g hg,d]
  let : CharP (E C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (w.world.inc.comp w.world.c),CharP.cast_eq_zero,map_zero])
  let D (g : G c) (k : Fin v) := w.world.inc (w.world.c (d g k))
  let Y (g : G c) (k : Fin v) := w.a.τ (x g k)
  have f (g k) : D g k ^ l = D g k := by
    unfold D d
    rw [← map_pow,← map_pow,← map_pow,ZMod.pow_card]
  have e (g k) : w.a.τ (D g k) = D g k :=
    (w.comm _).symm.trans (congrArg w.world.inc (w.world.fix _))
  change ∑ g ∈ S, ∑ k, D g k * x g k = _ at sum
  have T : w.world.inc (w.world.σ z) = ∑ g ∈ S, ∑ k, D g k * Y g k := by
    rw [show w.world.inc (w.world.σ z) = w.a.τ (w.world.inc z) from w.comm z,← sum]
    simp only [map_sum,map_mul,e,Y]
  have U : (w.world.inc (w.world.σ z))^l = ∑ g ∈ S, ∑ k, D g k * (Y g k)^l := by
    rw [T,← frobenius_def]
    simp only [map_sum]
    simp only [frobenius_def,mul_pow,f]
  apply w.world.inc.injective
  rw [← sum,map_add,map_add,map_mul,map_mul,map_pow,U,T,map_sum]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [r,map_sum,Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs => rhs; rw [eq g hg]
  simp only [map_mul,map_div₀,D,Y]
  ring

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`Family168`). -/
section
open II168 II106 II150 II155
namespace CandidateII.Joint.Long.II168
variable {lg : Prop}
variable {C I : Type} [Field C] {G : I → Type} {q l : ℕ} [hp : Fact l.Prime]
    [CharP C l] [Algebra (ZMod l) C] {t : Data l q I G}

theorem family (w : Setup C q) (loc : LocalChain lg t w.world) {J : Type} [Fintype J]
    (b : J → Σ i, G i) (m : J → ℕ) (unique : Function.Injective (fun j => (b j,m j)))
    (hm : ∀ j, valid l q (m j)) {v : ℕ} (η : Fin v → C) (ind : LinearIndependent (ZMod l) η)
    (x : J → Fin v → E C)
    (pos : ∀ j k, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x j k = w.world.ps y)
    (eq : ∀ j k, x j k =
      w.world.inc (w.world.c (η k) * weightAt w.world (m j) (t.p (b j).1 (b j).2) /
        (1 - (w.world.x^(m j))^(t.a (b j).1 (b j).2))^(t.b (b j).1 (b j).2)) +
      w.world.inc (weightAt w.world (m j) (t.A (b j).1)) * w.a.τ (x j k) +
      w.world.inc (weightAt w.world (m j) (t.B (b j).1)) * (w.a.τ (x j k))^l)
    (γ : J → Fin v → ZMod l) (j0 : J) (k0 : Fin v) (nz : γ j0 k0 ≠ 0)
    (same : ∀ j k, γ j k ≠ 0 → (b j).1=(b j0).1 ∧ m j=m j0)
    (z : O C)
    (sum : ∑ j, ∑ k, w.world.inc (w.world.c (algebraMap (ZMod l) C (γ j k))) * x j k =
      w.world.inc z) : False := by
  classical
  let c := (b j0).1
  let H := {j : J // (b j).1 = c ∧ m j = m j0}
  let e (j : H) : G c := cast (congrArg G j.property.1) (b j.val).2
  have be (j : H) : b j.val = ⟨c,e j⟩ := by
    apply Sigma.ext
    · exact j.property.1
    exact (cast_heq (congrArg G j.property.1) (b j.val).2).symm
  have inj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply unique
    exact Prod.ext (by dsimp only; rw [be i,be j,h]) (i.property.2.trans j.property.2.symm)
  let X := Function.extend e (fun j => x j.val) 0
  let Γ := Function.extend e (fun j => γ j.val) 0
  have xe (j : H) : X (e j) = x j.val := inj.extend_apply _ _ _
  have ge (j : H) : Γ (e j) = γ j.val := inj.extend_apply _ _ _
  let S := Finset.univ.image e
  apply combination w loc c (m j0) (hm j0) (fun _ => η) (fun _ => ind) X S _ _ Γ _ z
  · rw [Finset.sum_image inj.injOn,← sum]
    simp only [xe,ge]
    apply Fintype.sum_of_injective (fun j : H => j.val) Subtype.val_injective
    · intro j hj
      apply Finset.sum_eq_zero
      intro k _
      have h : γ j k = 0 := by
        by_contra hn
        exact hj ⟨⟨j,same j k hn⟩,rfl⟩
      simp [h]
    intro j; rfl
  · intro g hg k
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    rw [xe]
    exact pos j.val k
  · intro g hg k
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    rw [xe]
    have h := eq j.val k
    rw [be j,j.property.2] at h
    exact h
  · let i : H := ⟨j0,rfl,rfl⟩
    exact ⟨e i,Finset.mem_image_of_mem e (Finset.mem_univ i),k0,by rw [ge i]; exact nz⟩

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`Generic168`). -/
section
open II168 II106 II150 II155
namespace CandidateII.Joint.Long.II168
variable {C I J : Type} [Field C] [IsAlgClosed C] {G : I → Type}
    {l q v n : ℕ} [hp : Fact l.Prime] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l] [Fintype J]
    {t : Data l q I G} (w : Setup C q) (loc : LocalChain (1 < n+1) t w.world)
    (b : J → Σ i, G i) (m : J → ℕ)

include loc in
theorem generic (unique : Function.Injective (fun j => (b j,m j)))
    (hm : ∀ j, valid l q (m j)) (η : Fin v → C) (ind : LinearIndependent (ZMod l) η)
    (x : (J × Fin v) × Fin (n+1) → E C)
    (pos : ∀ i, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x i = w.world.ps y)
    (sol : ∀ i, w.world.inc (forcing w b m t η i) +
      mixed w.world.inc l (param w b m v t.A) (param w b m v t.B) (param w b m v t.D)
        (n+1) (w.a.τ ∘ x) i = x i)
    (den : II166.KDense (fun y => lines l (param w b m v t.A) (param w b m v t.B)
      (param w b m v t.D) (n+1) (w.σ ∘ y))) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc x) := by
  classical
  obtain ⟨ord,ear⟩ := order (K:=J × Fin v) (N:=n+1)
  let := ord
  apply (injective_iff_map_eq_zero _).mpr
  intro P van
  by_contra nz
  have H := reduce (param w b m v t.A) (param w b m v t.B) (param w b m v t.D)
    ear w.world.inc w.σ w.a.τ (fun a => (w.comm a).symm) x (forcing w b m t η)
    sol (fun i => (loc.2.1 (b i.1).1 _ (hm i.1)).1)
    (fun i => (loc.2.1 (b i.1).1 _ (hm i.1)).2.1) den ⟨P,nz,van⟩
  obtain ⟨R,γ,⟨j,k⟩,d,lin,add,nonzero,same,sum⟩ :=
    common w loc (fun i : J × Fin v => (b i.1).1) (fun i => m i.1) (fun i => hm i.1) x H
  let : CharP (E C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (w.world.inc.comp w.world.c),CharP.cast_eq_zero,map_zero])
  let : Algebra (ZMod l) (O C) := (w.world.c.comp (algebraMap (ZMod l) C)).toAlgebra
  obtain ⟨z,hz⟩ := extract w.world.inc R lin add (fun i => x (i,0)) γ d sum
  rw [Fintype.sum_prod_type] at hz
  apply family w loc b m unique hm η ind (fun i k => x ((i,k),0))
    (fun i k => pos _) _ (fun i k => γ (i,k)) j k nonzero (fun i k => same (i,k)) z hz
  intro i r
  have eq := sol ((i,r),0)
  have base (Y : (J × Fin v) × Fin (n+1) → E C) (A B D : J × Fin v → E C) :
      lines l A B D (n+1) Y ((i,r),0) =
      A (i,r) * Y ((i,r),0) + B (i,r) * Y ((i,r),0)^l := by
    exact add_zero _
  unfold mixed at eq
  rw [base,← add_assoc] at eq
  exact eq.symm

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`ScalarPoint168`). -/
section
open II168 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II166 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II168
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable (η : Fin d.P.natDegree → C)

variable [CharP (O C) l] [IsAlgClosed C]
include rep in
theorem mixDen (loc : LocalChain (1 < d.Q.natDegree) t w.world) (cop : Nat.Coprime q l)
    (inv : IsUnit (basis d w η))
    (tw : ∀ i j, (∑ k, basis d w η i k * mat d w k j) = (basis d w η i j)^l) :
    KDense (fun y => lines l (param w (bs g) (ms g) d.P.natDegree t.A)
      (param w (bs g) (ms g) d.P.natDegree t.B) (param w (bs g) (ms g) d.P.natDegree t.D)
      d.Q.natDegree (w.σ ∘ y)) := by
  let f (y : Plane g d → O C) := bundle l (Wt g w t.A) (Wt g w t.B) (Wt g w t.D)
    (mat d w) (w.σ ∘ y)
  have D : KDense f := densityDown (bottom g r w) f _ (anchor_inj g a gp)
    (aligned g a gp r rep w) (II166.firstLevel g a gp r rep w loc.kernel cop)
  apply mixDense _ inv f _ _ D
  intro y
  unfold f
  rw [twist _ _ _ _ _ tw,mixComm w.σ (basis d w η) (fun _ _ => w.world.fix _)]
  rfl

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`ScalarPoint168`). -/
section
open II168 II106 II150 II155
namespace CandidateII.Joint.Long.II168
variable {C I J : Type} [Field C] [IsAlgClosed C] {G : I → Type}
    {l q v n : ℕ} [hp : Fact l.Prime] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l] [Fintype J]
    {t : Data l q I G} (w : Setup C q) (loc : LocalChain (1 < n) t w.world)
    (b : J → Σ i, G i) (m : J → ℕ)

include loc in
theorem anyGeneric (hn : 0 < n) (unique : Function.Injective (fun j => (b j,m j)))
    (hm : ∀ j, valid l q (m j)) (η : Fin v → C) (ind : LinearIndependent (ZMod l) η)
    (x : (J × Fin v) × Fin n → E C)
    (pos : ∀ i, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x i = w.world.ps y)
    (sol : ∀ i, w.world.inc (forcing w b m t η i) +
      mixed w.world.inc l (param w b m v t.A) (param w b m v t.B) (param w b m v t.D)
        n (w.a.τ ∘ x) i = x i)
    (den : II166.KDense (fun y => lines l (param w b m v t.A) (param w b m v t.B)
      (param w b m v t.D) n (w.σ ∘ y))) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc x) := by
  cases n with
  | zero => omega
  | succ n => exact generic w loc b m unique hm η ind x pos sol den

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`ScalarPoint168`). -/
section
open II168 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II166 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II168
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [CharP (O C) l] [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
include rep in
theorem genericZero (loc : LocalChain (1 < d.Q.natDegree) t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc (baseX g a gp w)) := by
  obtain ⟨η,li,inv,tw⟩ := II164.moore (l:=l) d.P d.p d.p0 d.unit (redCoeffs l j C)
  have inv' : IsUnit (basis d w η) := inv.map w.world.c.mapMatrix
  have tw' (i j) : ∑ k, basis d w η i k * mat d w k j = (basis d w η i j)^l := by
    simpa only [basis,II168.mat,U,Matrix.of_apply,map_sum,map_mul,map_pow] using congrArg w.world.c (tw i j)
  apply mixInj _ _ inv'
  exact anyGeneric w loc (bs g) (ms g) d.q0 (uniqueRoot g)
    (fun z => g.validSite z.1 z.2) η li _ (mixPos g a gp w η co)
    (mixSol g a gp r rep w η co tw') (mixDen g a gp r rep w η loc cop inv' tw')

end CandidateII.Joint.Long.II168
end

/-! From `II168` (`Return168`). -/
section
open II168 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II166 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II168
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [CharP (O C) l] [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
include rep in
theorem genericLayerZero (loc : LocalChain (1 < d.Q.natDegree) t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    Function.Injective (eval₂Hom w.world.inc (fun k : {k // level0 g.columns k} =>
      rawScalar g.columns w k.val)) := by
  let s := g.columns
  choose e he using fun k : {k // level0 g.columns k} =>
    anchorCovers g a gp (s.index k.val.val).1 k.val.property
  have back (k : {k // level0 g.columns k}) :
      s.index.symm ⟨anchor g a gp (e k),⟨0,(g.layout _).2.1⟩⟩ = k.val.val := by
    apply s.index.injective
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext (he k)
    have aux {a b : ℕ} (i : Fin a) (j : Fin b) (h : a = b) (v : i.val = j.val) :
        HEq i j := by subst b; exact heq_of_eq (Fin.ext v)
    apply aux
    · exact congrArg s.len (he k)
    · exact Eq.symm k.property
  have hinj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    rw [← back i,← back j,h]
  have H := (genericZero g a gp r rep w loc cop co).comp (rename_injective e hinj)
  have E : eval₂Hom w.world.inc (fun k : {k // level0 g.columns k} =>
      rawScalar g.columns w k.val) =
      (eval₂Hom w.world.inc (baseX g a gp w)).comp (rename e).toRingHom := by
    ext k
    · simp
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X,
        eval₂Hom_X',baseX,Function.comp_apply,project,rawScalar]
      exact congrArg (point s w.world) (back k).symm
  rw [E]
  exact H

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]

end CandidateII.Joint.Long.II168
end
