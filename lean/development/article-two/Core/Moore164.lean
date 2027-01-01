import Core.Return162
open Polynomial
noncomputable section
namespace II164
variable {k : Type} [Field k] {l n : ℕ} [hp : Fact l.Prime] [CharP k l] [Algebra (ZMod l) k]
def lin (l : ℕ) (v : Fin n → k) : Polynomial k :=
  ∑ i, C (v i) * X^(l^i.val)

omit [CharP k l] [Algebra (ZMod l) k] in
theorem low (v : Fin n → k) : (lin l v).natDegree < l^n := by
  have pos := pow_pos hp.out.pos n
  have le : (lin l v).natDegree ≤ l^n - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have h : l^i.val < l^n := pow_lt_pow_right₀ hp.out.one_lt i.isLt
    omega
  omega

omit [CharP k l] [Algebra (ZMod l) k] in
theorem inject (v : Fin n → k) (h : lin l v = 0) : v = 0 := by
  ext i
  have e := congrArg (fun p : Polynomial k => p.coeff (l^i.val)) h
  simp only [lin,finsetSum_coeff,coeff_C_mul_X_pow,
    (pow_right_strictMono₀ hp.out.one_lt).injective.eq_iff,Fin.val_inj,coeff_zero] at e
  simpa using e

omit hp [Algebra (ZMod l) k] in
theorem separ (v : Fin n → k) (hn : 0 < n) (hv : v ⟨0,hn⟩ ≠ 0) :
    (X^(l^n) + lin l v).Separable := by
  let i : Fin n := ⟨0,hn⟩
  have der (m : ℕ) (hm : 0 < m) : derivative (X^(l^m) : Polynomial k) = 0 := by
    simp [derivative_pow,zero_pow hm.ne']
  have d : derivative (lin l v) = C (v i) := by
    rw [lin,map_sum,Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hj
      have h : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
      rw [derivative_C_mul,der _ h,mul_zero]
    · simp
  rw [separable_def,derivative_add,der n hn,zero_add,d]
  exact ⟨0,C (v i)⁻¹,by rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ hv,map_one]⟩

def additive (v : Fin n → k) : k →ₗ[ZMod l] k where
  toFun x := ∑ i, x^(l^i.val) * v i
  map_add' x y := by simp [add_pow_expChar_pow,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Algebra.smul_def,mul_pow,← map_pow,ZMod.pow_card_pow,Finset.mul_sum,mul_assoc]

theorem valLin (v : Fin n → k) (x : k) : aeval x (lin l v) = additive (l := l) v x := by
  simp [lin,additive]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem basisUnit (V : Submodule (ZMod l) k) [Fintype V] (size : Fintype.card V = l^n)
    (b : Module.Basis (Fin n) (ZMod l) V) :
    IsUnit (Matrix.of fun a i : Fin n => (b a : k)^(l^i.val)) := by
  let M := Matrix.of fun a i : Fin n => (b a : k)^(l^i.val)
  have ker (v : Fin n → k) (h : M.mulVec v = 0) : v = 0 := by
    have H (y : V) : additive (l := l) v y.val = 0 := by
      have E : (additive (l := l) v).comp V.subtype = 0 := by
        apply b.ext
        intro i
        exact congrFun h i
      exact LinearMap.congr_fun E y
    apply inject (l := l)
    by_contra hn
    have sub : (V : Set k) ⊆ (lin l v).rootSet k := fun y hy =>
      mem_rootSet.mpr ⟨hn,(valLin v y).trans (H ⟨y,hy⟩)⟩
    have bd := (Set.ncard_le_ncard sub (lin l v |>.rootSet_finite k)).trans (ncard_rootSet_le _ _)
    rw [← Nat.card_coe_set_eq] at bd
    change Nat.card V ≤ _ at bd
    rw [Nat.card_eq_fintype_card,size] at bd
    exact (low (l := l) v).not_ge bd
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  exact sub_eq_zero.mp (ker (v-w) (by rw [Matrix.mulVec_sub];exact sub_eq_zero.mpr h))

theorem rootBasis [IsAlgClosed k] (v : Fin n → k) (hn : 0 < n) (hv : v ⟨0,hn⟩ ≠ 0) :
    ∃ η : Fin n → k, LinearIndependent (ZMod l) η ∧
      IsUnit (Matrix.of fun a b : Fin n => η a ^ (l^b.val)) ∧
      ∀ a, η a ^ (l^n) + ∑ i, η a ^ (l^i.val) * v i = 0 := by
  let P := X^(l^n) + lin l v
  have hd : P.natDegree = l^n := by
    have e : (lin l v).natDegree < (X^(l^n) : Polynomial k).natDegree := by
      rw [natDegree_X_pow]; exact low v
    exact (natDegree_add_eq_left_of_natDegree_lt e).trans (natDegree_X_pow _)
  have nz : P ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hd
    exact (pow_pos hp.out.pos n).ne hd
  have mem (x : k) : x ∈ P.rootSet k ↔ x^(l^n) + additive (l := l) v x = 0 := by
    rw [mem_rootSet,and_iff_right nz]
    simp only [P,map_add,map_pow,aeval_X,valLin]
  let V : Submodule (ZMod l) k := {
    carrier := P.rootSet k
    zero_mem' := (mem 0).mpr (by simp [zero_pow (pow_pos hp.out.pos n).ne'])
    add_mem' := by
      intro x y hx hy
      rw [mem,add_pow_expChar_pow,map_add,add_add_add_comm,(mem x).mp hx,(mem y).mp hy,add_zero]
    smul_mem' := by
      intro c x hx
      rw [mem,map_smul,Algebra.smul_def,Algebra.smul_def,mul_pow,← map_pow,ZMod.pow_card_pow,
        ← mul_add,(mem x).mp hx,mul_zero] }
  have fin : Finite V := (P.rootSet_finite k).to_subtype
  let inst : Fintype V := Fintype.ofFinite V
  have card : Fintype.card V = l^n := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (P.rootSet k) = _
    rw [@Nat.card_eq_fintype_card (P.rootSet k) (P.rootSetFintype k)]
    exact (card_rootSet_eq_natDegree (K := k) (separ (l := l) v hn hv) (IsAlgClosed.splits_domain _)).trans hd
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  have rank : Module.finrank (ZMod l) V = n := by
    rw [Module.card_eq_pow_finrank (K := ZMod l), ZMod.card] at card
    exact (pow_right_strictMono₀ hp.out.one_lt).injective card
  let b := Module.finBasisOfFinrankEq (ZMod l) V rank
  exact ⟨fun i => (b i).val,b.linearIndependent.map' V.subtype (Submodule.ker_subtype _),
    basisUnit V card b, fun a => (mem _).mp (b a).property⟩

theorem moore {K : Type} [Field K] {R : Subring K} {l : ℕ} [Fact l.Prime]
    (P : Polynomial R) (p : P.Monic) (p0 : 0 < P.natDegree) (unit : IsUnit (P.coeff 0))
    {C : Type} [Field C] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] (ρ : R →+* C) :
    ∃ η : Fin P.natDegree → C, LinearIndependent (ZMod l) η ∧
    IsUnit (Matrix.of fun a b : Fin P.natDegree => η a ^ (l^b.val)) ∧
    ∀ a b : Fin P.natDegree, (∑ i : Fin P.natDegree, η a ^ (l^i.val) * ρ (II157.mulX P i b)) =
      (η a ^ (l^b.val))^l := by
  obtain ⟨η,li,mu,h⟩ := rootBasis (l := l) (fun i : Fin P.natDegree => ρ (P.coeff i.val))
    p0 (unit.map ρ).ne_zero
  refine ⟨η,li,mu,fun a b => ?_⟩
  rw [← pow_mul,← pow_succ]
  rcases (Nat.lt_or_eq_of_le b.isLt) with he|he
  · have eq (i : Fin P.natDegree) : b.val+1 = i.val ↔ (⟨b.val+1,he⟩ : Fin P.natDegree) = i :=
      ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [II157.step P p _ b he,eq,apply_ite]
  · simp only [II157.last P p _ b he,map_neg,mul_neg,Finset.sum_neg_distrib]
    rw [show b.val+1 = P.natDegree from he]
    exact (eq_neg_of_add_eq_zero_left (h a)).symm

end II164
