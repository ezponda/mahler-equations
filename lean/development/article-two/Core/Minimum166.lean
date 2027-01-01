import Core.Powers129
import Mathlib.FieldTheory.IsAlgClosed.Basic
noncomputable section
namespace II166
open Polynomial
variable {Ω ι : Type} [Field Ω] [Infinite Ω] [Fintype ι] [DecidableEq ι]
def value (P : ι → Ω[X]) (x : ι → Ω) := ∑ i, (P i).eval (x i)
def Add (P : ι → Ω[X]) := ∀ i x y, (P i).eval (x+y) = (P i).eval x + (P i).eval y
def Rel (S : AddSubgroup (ι → Ω)) (P : ι → Ω[X]) := Add P ∧ ∀ x ∈ S, value P x = 0

omit [Fintype ι] [Infinite Ω] [DecidableEq ι] in
theorem az {P : ι → Ω[X]} (h : Add P) (i) : (P i).eval 0 = 0 := by
  simpa using (h i 0 0).symm

omit [Infinite Ω] in
theorem single {P : ι → Ω[X]} (h : Add P) (i) (x : Ω) :
    value P (Pi.single i x) = (P i).eval x := by
  unfold value
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [Pi.single_eq_of_ne hj,az h]
  · simp

omit [Infinite Ω] [DecidableEq ι] in
theorem vadd {P : ι → Ω[X]} (h : Add P) (x y : ι → Ω) :
    value P (x+y) = value P x + value P y := by
  simp only [value,Pi.add_apply,h _,Finset.sum_add_distrib]

omit [Infinite Ω] [DecidableEq ι] in
theorem rep {κ : Type} (P : ι → Ω[X]) (g : ι → MvPolynomial κ Ω) :
    ∃ Q : MvPolynomial κ Ω, ∀ x : κ → Ω, MvPolynomial.eval x Q =
      value P (fun i => MvPolynomial.eval x (g i)) := by
  refine ⟨∑ i, (P i).sum fun n b => MvPolynomial.C b * (g i)^n,?_⟩
  intro x
  simp only [value,eval_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow,MvPolynomial.eval_C]

omit [Infinite Ω] in
theorem detect (j : ι) (S : AddSubgroup (ι → Ω))
    (proj : ∀ P : MvPolynomial {i // i ≠ j} Ω,
      (∀ x ∈ S, MvPolynomial.eval (fun i => x i.val) P = 0) → P = 0)
    (P : ι → Ω[X]) (h : Rel S P) (hj : P j = 0) : ∀ x, value P x = 0 := by
  let g (i : ι) : MvPolynomial {i // i ≠ j} Ω := if hi : i ≠ j then MvPolynomial.X ⟨i,hi⟩ else 0
  obtain ⟨Q,hQ⟩ := rep P g
  have E (x : ι → Ω) : MvPolynomial.eval (fun i => x i.val) Q = value P x := by
    rw [hQ]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = j
    · simp [hi,hj]
    · simp [g,hi]
  have z := proj Q fun x hx => (E x).trans (h.2 x hx)
  intro x
  rw [← E,z,map_zero]

omit [Infinite Ω] in
theorem initial (l : ℕ) [Fact l.Prime] [CharP Ω l] [Infinite Ω]
    (S : AddSubgroup (ι → Ω))
    (nd : ∃ P : MvPolynomial ι Ω, P ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval x P = 0) :
    ∃ P : ι → Ω[X], Rel S P ∧ ¬ ∀ x, value P x = 0 := by
  classical
  have e : ∃ n, ∃ P : MvPolynomial ι Ω, P ≠ 0 ∧ (∀ x ∈ S, MvPolynomial.eval x P = 0) ∧
      P.totalDegree = n := by
    obtain ⟨P,hP,h⟩ := nd
    exact ⟨_,P,hP,h,rfl⟩
  obtain ⟨P,hP,h,hn⟩ := Nat.find_spec e
  have pos : 0 < P.totalDegree := by
    by_contra! hz
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have h0 := h 0 S.zero_mem
    rw [eq,MvPolynomial.eval_C] at h0
    exact hP (by rw [eq,h0,map_zero])
  have least (Q : MvPolynomial ι Ω) (z : ∀ x ∈ S, MvPolynomial.eval x Q = 0)
      (b : Q.totalDegree < P.totalDegree) : Q = 0 := by
    by_contra hq
    exact (Nat.find_min e (hn ▸ b)) ⟨Q,hq,z,rfl⟩
  have H := (II129.decomposition l S P pos h least).1
  refine ⟨II129.axis P,⟨?_,fun x hx => (H x).symm.trans (h x hx)⟩,?_⟩
  · intro i x y
    simp only [II129.axisEval,Pi.single_add]
    rw [← II127.evalTr,sub_eq_iff_eq_add'.mp (II127.minimal S P pos h least _),
      map_add,MvPolynomial.eval_C]
  · intro hx
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero,H]
    exact hx x

def Least (j : ι) (S : AddSubgroup (ι → Ω)) (P : ι → Ω[X]) :=
  ∀ Q : ι → Ω[X], Rel S Q → (Q j).natDegree < (P j).natDegree → ∀ x, value Q x = 0

theorem chooseMin (l : ℕ) [Fact l.Prime] [CharP Ω l] (j : ι) (S : AddSubgroup (ι → Ω))
    (proj : ∀ P : MvPolynomial {i // i ≠ j} Ω,
      (∀ x ∈ S, MvPolynomial.eval (fun i => x i.val) P = 0) → P = 0)
    (nd : ∃ P : MvPolynomial ι Ω, P ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval x P = 0) :
    ∃ P : ι → Ω[X], Rel S P ∧ (P j).Monic ∧ 0 < (P j).natDegree ∧ Least j S P := by
  classical
  have e : ∃ n, ∃ P : ι → Ω[X], Rel S P ∧ P j ≠ 0 ∧ (P j).natDegree = n := by
    obtain ⟨P,hP,h⟩ := initial l S nd
    exact ⟨_,P,hP,fun hj => h (detect j S proj P hP hj),rfl⟩
  obtain ⟨P,hP,hj,hn⟩ := Nat.find_spec e
  have h0 := leadingCoeff_ne_zero.mpr hj
  let c := (P j).leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero h0
  have pos : 0 < (P j).natDegree := by
    by_contra! hz
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
    exact hj (by rw [eq,coeff_zero_eq_eval_zero,az hP.1,map_zero])
  refine ⟨fun i => P i * C c, ⟨?_,?_⟩,monic_mul_leadingCoeff_inv hj,?_,?_⟩
  · intro i x y; simp only [eval_mul,eval_C,hP.1 i,add_mul]
  · intro x hx
    simp only [value,eval_mul,eval_C,← Finset.sum_mul]
    exact mul_eq_zero_of_left (hP.2 x hx) _
  · dsimp only; rwa [mul_comm,natDegree_C_mul hc]
  · intro Q hQ b
    dsimp only at b; rw [mul_comm,natDegree_C_mul hc,hn] at b
    apply detect j S proj Q hQ
    by_contra hq
    exact (Nat.find_min e b) ⟨Q,hQ,hq,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem extract (l : ℕ) [Fact l.Prime] [CharP Ω l] [IsAlgClosed Ω]
    (P : Ω[X]) (h : ∀ x y, P.eval (x+y) = P.eval x + P.eval y) (hz : P.coeff 1 = 0) :
    ∃ Q : Ω[X], Q^l = P := by
  choose b hb using fun n => IsAlgClosed.exists_pow_nat_eq (P.coeff n) (Fact.out : l.Prime).pos
  refine ⟨∑ n ∈ P.support, C (b n) * X^(n/l),?_⟩
  apply Polynomial.funext
  intro x
  rw [eval_pow,eval_finsetSum,← frobenius_def,map_sum,eval_eq_sum (p:=P)]
  apply Finset.sum_congr rfl
  intro n hn
  have dvd : l ∣ n := by
    obtain ⟨k,hk⟩ := II129.powers l P h hn
    cases k with
    | zero => simp [hk,hz,mem_support_iff] at hn
    | succ k => rw [hk,pow_succ]; exact dvd_mul_left _ _
  rw [frobenius_def,eval_mul,eval_C,eval_pow,eval_X,mul_pow,hb,← pow_mul,Nat.div_mul_cancel dvd]

theorem nonzeroLinear (l : ℕ) [hl : Fact l.Prime] [CharP Ω l] [IsAlgClosed Ω]
    (j : ι) (S : AddSubgroup (ι → Ω)) (P : ι → Ω[X])
    (h : Rel S P) (pos : 0 < (P j).natDegree) (least : Least j S P) :
    ∃ i, (P i).coeff 1 ≠ 0 := by
  by_contra! hz
  choose Q hQ using fun i => extract l (P i) (h.1 i) (hz i)
  have f (i) (x) : frobenius Ω l ((Q i).eval x) = (P i).eval x := by
    rw [frobenius_def,← eval_pow,hQ]
  have F (x) : frobenius Ω l (value Q x) = value P x := by
    simp only [value,map_sum,f]
  have r : Rel S Q := by
    constructor
    · intro i x y
      apply frobenius_inj Ω l
      rw [map_add,f,f,f,h.1]
    · intro x hx
      apply frobenius_inj Ω l
      rw [F,map_zero,h.2 x hx]
  have deg : (P j).natDegree = l*(Q j).natDegree := by rw [← hQ,natDegree_pow]
  have b : (Q j).natDegree < (P j).natDegree := by
    rw [deg] at pos ⊢
    exact lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left pos) hl.out.one_lt
  have E : P j = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_zero,← single h.1,← F,least Q r b,map_zero]
  simp [E] at pos

omit [Fintype ι] [DecidableEq ι] [Infinite Ω] in
theorem cancelDeg (p : Ω[X]) (hp : p.Monic) (pos : 0 < p.natDegree)
    (σ : Ω ≃+* Ω) (a : Ω) (ha : a ≠ 0) :
    ((p.comp (C a * X)).map σ.toRingHom - C (σ (a^p.natDegree)) * p).natDegree <
      p.natDegree := by
  let A := (p.comp (C a * X)).map σ.toRingHom
  let B := C (σ (a^p.natDegree)) * p
  have hn : σ (a^p.natDegree) ≠ 0 := by simp [ha]
  have da : A.natDegree = p.natDegree := by
    unfold A; rw [natDegree_map_eq_of_injective σ.toRingHom.injective,
      natDegree_comp,natDegree_C_mul_X a ha,mul_one]
  have db : B.natDegree = p.natDegree := natDegree_C_mul hn
  have an := ne_zero_of_natDegree_gt (pos.trans_eq da.symm)
  have bn := ne_zero_of_natDegree_gt (pos.trans_eq db.symm)
  have d : A.degree = B.degree := by rw [degree_eq_natDegree an,degree_eq_natDegree bn,da,db]
  have lc : A.leadingCoeff = B.leadingCoeff := by
    unfold A B
    rw [leadingCoeff_map_of_injective σ.toRingHom.injective,
      leadingCoeff_comp (by rw [natDegree_C_mul_X a ha]; decide),
      leadingCoeff_C_mul_X,leadingCoeff_mul,leadingCoeff_C,hp.leadingCoeff,one_mul,mul_one]
    rfl
  change (A-B).natDegree < _
  by_cases z : A-B = 0
  · simpa [z] using pos
  have H := degree_sub_lt_left d an lc
  rw [degree_eq_natDegree z,degree_eq_natDegree an,da] at H
  exact_mod_cast H

omit [Infinite Ω] in
theorem mapped (σ : Ω ≃+* Ω) (P : Ω[X]) (x : Ω) :
    (P.map σ.toRingHom).eval (σ x) = σ (P.eval x) :=
  (eval_map σ.toRingHom _).trans (eval₂_at_apply σ.toRingHom x)

theorem identity (j : ι) (S : AddSubgroup (ι → Ω))
    (σ : Ω ≃+* Ω) (L : (ι → Ω) →+ (ι → Ω))
    (poly : ∀ i, ∃ P : MvPolynomial ι Ω, ∀ x, L x i = MvPolynomial.eval x P)
    (stable : ∀ x ∈ S, L (σ ∘ x) ∈ S) (a : Ω) (ha : a ≠ 0)
    (axis : ∀ x, L (Pi.single j x) = Pi.single j (a*x))
    (P : ι → Ω[X]) (h : Rel S P) (mon : (P j).Monic) (pos : 0 < (P j).natDegree)
    (least : Least j S P) :
    ∀ y : ι → Ω, ∑ i, (P i).eval (L y i) =
      a^(P j).natDegree * ∑ i, ((P i).map σ.toRingHom).eval (y i) := by
  let c := a^(P j).natDegree
  choose g hg using poly
  obtain ⟨R,hR⟩ := rep P g
  have E (x) : MvPolynomial.eval x R = value P (L x) := by
    rw [hR]
    congr 1
    funext i; exact (hg i x).symm
  let Q (i : ι) := (II129.axis R i).map σ.symm.toRingHom - C (σ.symm c) * P i
  have F (i) (x : Ω) : (Q i).eval x =
      σ.symm (value P (L (Pi.single i (σ x)))) - σ.symm c * (P i).eval x := by
    have e := mapped σ.symm (II129.axis R i) (σ x)
    rw [σ.symm_apply_apply,II129.axisEval,E] at e
    unfold Q
    rw [eval_sub,eval_mul,eval_C,e]
  let D : (ι → Ω) →+ Ω := {
    toFun := fun x => value P (L x)
    map_zero' := by simp [value,az h.1]
    map_add' := by intro x y; rw [map_add,vadd h.1] }
  have V (x : ι → Ω) : value Q x = σ.symm (value P (L (σ ∘ x))) - σ.symm c * value P x := by
    have sum : ∑ i, Pi.single i (σ (x i)) = σ ∘ x := by
      funext a
      rw [Finset.sum_apply,Finset.sum_eq_single a]
      · simp
      · intro i _ hi; rw [Pi.single_eq_of_ne hi.symm]
      · simp
    have de := congrArg D sum
    rw [map_sum] at de
    unfold value
    simp only [F,Finset.sum_sub_distrib,← map_sum,← Finset.mul_sum]
    exact congrArg (fun z => σ.symm z - σ.symm c * value P x) de
  have qrel : Rel S Q := by
    constructor
    · intro i x y
      simp only [F,map_add,Pi.single_add,vadd h.1,h.1 i,mul_add]
      exact add_sub_add_comm _ _ _ _
    · intro x hx
      rw [V,h.2 _ (stable x hx),h.2 _ hx,map_zero,mul_zero,sub_zero]
  have axisR : II129.axis R j = (P j).comp (C a * X) := by
    apply Polynomial.funext
    intro x
    rw [II129.axisEval,E,axis,single h.1,eval_comp,eval_mul,eval_C,eval_X]
  have deg : (Q j).natDegree < (P j).natDegree := by
    unfold Q
    rw [axisR]
    exact cancelDeg _ mon pos σ.symm a ha
  intro y
  let x := σ.symm ∘ y
  have hx : σ ∘ x = y := by funext i; simp [x]
  have e := least Q qrel deg x
  rw [V,hx,sub_eq_zero] at e
  have H := congrArg σ e
  rw [σ.apply_symm_apply,map_mul,σ.apply_symm_apply] at H
  refine H.trans ?_
  unfold value
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (mapped σ (P i) (x i)).symm.trans (by simp [x])

omit [Infinite Ω] in
theorem minimum (l : ℕ) [Fact l.Prime] [IsAlgClosed Ω] [CharP Ω l]
    (j : ι) (S : AddSubgroup (ι → Ω))
    (proj : ∀ P : MvPolynomial {i // i ≠ j} Ω,
      (∀ x ∈ S, MvPolynomial.eval (fun i => x i.val) P = 0) → P = 0)
    (nd : ∃ P : MvPolynomial ι Ω, P ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval x P = 0)
    (σ : Ω ≃+* Ω) (L : (ι → Ω) →+ (ι → Ω))
    (poly : ∀ i, ∃ P : MvPolynomial ι Ω, ∀ x, L x i = MvPolynomial.eval x P)
    (stable : ∀ x ∈ S, L (σ ∘ x) ∈ S) (a : Ω) (ha : a ≠ 0)
    (axis : ∀ x, L (Pi.single j x) = Pi.single j (a*x)) :
    ∃ (P : ι → Polynomial Ω) (M : ℕ),
      (∀ i x y, (P i).eval (x+y) = (P i).eval x + (P i).eval y) ∧
      (∀ x ∈ S, ∑ i, (P i).eval (x i) = 0) ∧ (P j).Monic ∧ (P j).natDegree = M ∧ 0 < M ∧
      (∀ y : ι → Ω, ∑ i, (P i).eval (L y i) =
        a^M * ∑ i, ((P i).map σ.toRingHom).eval (y i)) ∧ ∃ i, (P i).coeff 1 ≠ 0 := by
  obtain ⟨P,h,mon,pos,least⟩ := chooseMin l j S proj nd
  exact ⟨P,_,h.1,h.2,mon,rfl,pos,identity j S σ L poly stable a ha axis P h mon pos least,
    nonzeroLinear l j S P h pos least⟩

end II166
