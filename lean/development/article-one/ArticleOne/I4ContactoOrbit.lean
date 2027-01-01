import ArticleOne.I4ContactoProjection
open Polynomial
noncomputable section
namespace I4Contacto
variable {K : Type*} [Field K]

lemma orbitAway (G : Subgroup Kˣ) [Fintype G] (a b : Kˣ) (P : RatFunc K)
    (only : ∀ c : Kˣ, c ≠ 1 → Reg (c : K) P)
    (apart : ∀ η : G, η.val*a ≠ b) : Reg (b : K) (orbitPart G a P) := by
  apply regSum
  intro η
  apply regMove
  rw [← Units.val_mul]
  exact only _ (fun h => apart η (inv_mul_eq_one.mp h))

lemma regFinset {ι : Type*} (T : Finset ι) {a : K} (F : ι → RatFunc K)
    (h : ∀ i ∈ T, Reg a (F i)) : Reg a (∑ i ∈ T, F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Reg]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma shiftDeg (a : Kˣ) (P : K[X]) : (shift a P).natDegree = P.natDegree := by
  change (P.comp _).natDegree = _
  rw [natDegree_comp,natDegree_C_mul a.ne_zero,natDegree_X,mul_one]

lemma rotDeg (a : Kˣ) (F : RatFunc K) : (rot a F).intDegree = F.intDegree := by
  by_cases z : F = 0
  · simp [z]
  have n := (map_ne_zero_iff (shift a) (shift_inj a)).mpr (RatFunc.num_ne_zero z)
  have d := RatFunc.map_denom_ne_zero (shift a) (shift_inj a) F
  rw [rot,RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply,div_eq_mul_inv,
    RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero n) (inv_ne_zero (RatFunc.algebraMap_ne_zero d)),
    RatFunc.intDegree_inv,RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,
    shiftDeg,shiftDeg,← sub_eq_add_neg]
  rfl

lemma degreeSum {ι : Type*} (T : Finset ι) (F : ι → RatFunc K)
    (h : ∀ i, (F i).intDegree ≤ 0) : (∑ i ∈ T, F i).intDegree ≤ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact addDegree (D := 0) (h i) ih

theorem removeHigh (G : Subgroup Kˣ) [Fintype G] (F : RatFunc K) (High : Kˣ → Prop)
    (constant : ∀ a : Kˣ, High a → ∀ ξ : G, High (ξ.val*a) → Same F (ξ.val*a) a) :
    ∃ U : RatFunc K, (∀ ξ : G, rot ξ.val U = U) ∧ Reg 0 U ∧ U.intDegree ≤ 0 ∧
      ∀ a : Kˣ, High a → Reg (a : K) (F-U) := by
  classical
  have fin : Set.Finite {a : Kˣ | High a ∧ ¬ Reg (a : K) F} := by
    refine ((F.denom.roots.toFinset.finite_toSet).preimage
      (f := fun a : Kˣ => (a : K)) Units.val_injective.injOn).subset ?_
    intro a ha
    exact Multiset.mem_toFinset.mpr ((mem_roots (RatFunc.denom_ne_zero F)).mpr
      (not_ne_iff.mp ha.2))
  have cover : ∀ a : Kˣ, High a → ¬ Reg (a : K) F → a ∈ fin.toFinset :=
    fun a ha bad => fin.mem_toFinset.mpr ⟨ha,bad⟩
  generalize fin.toFinset = T at cover
  clear fin
  induction T using Finset.induction_on generalizing High with
  | empty =>
    refine ⟨0,by simp,by simp [Reg],by simp,?_⟩
    intro a ha
    rw [sub_zero]
    exact by_contradiction fun e => Finset.notMem_empty a (cover a ha e)
  | insert a T na ih =>
    by_cases ha : High a
    · let H := fun b : Kˣ => High b ∧ ∀ η : G, η.val*a ≠ b
      obtain ⟨U,inv,reg,deg,good⟩ := ih H (fun b hb ξ hx => constant b hb.1 ξ hx.1)
        (fun b hb bad => (Finset.mem_insert.mp (cover b hb.1 bad)).resolve_left
          (fun e => hb.2 1 (by simp [e])))
      obtain ⟨P,only,base,rp,dp⟩ := principal (rot a (F-U))
      refine ⟨U + orbitPart G a P, ?_, ?_, ?_, ?_⟩
      · intro ξ
        rw [map_add,inv ξ,orbitFixed]
      · apply reg.add
        apply regSum
        intro η
        apply regMove
        rwa [mul_zero]
      · apply addDegree (D := 0) deg
        apply degreeSum
        intro i
        rw [rotDeg]
        exact dp
      intro b hb
      rw [← sub_sub]
      by_cases away : ∀ η : G, η.val*a ≠ b
      · exact (good b ⟨hb,away⟩).sub (orbitAway G a b P only away)
      push Not at away
      obtain ⟨η,rfl⟩ := away
      apply orbitMatches G a P (F-U) only base η
      unfold Same
      rw [map_sub,map_sub,← rot_mul a η.val U,inv η,sub_sub_sub_cancel_right]
      exact constant a ha η hb
    · exact ih High constant (fun b hb bad =>
        (Finset.mem_insert.mp (cover b hb bad)).resolve_left (fun e => ha (e ▸ hb)))

theorem zeroSlope (G : Subgroup Kˣ) [Fintype G] (F : RatFunc K) (High : Kˣ → Prop)
    (H : Finset Kˣ) (stable : ∀ a, High a → ∀ η ∈ H, Same F (η*a) a)
    (small : ∀ ξ : G, (rot ξ.val F-F).denom.natDegree < H.card) :
    ∃ U : RatFunc K, (∀ ξ : G, rot ξ.val U = U) ∧ Reg 0 U ∧
      RatFunc.eval (RingHom.id K) 0 U = 0 ∧ U.intDegree ≤ 0 ∧
      ∀ a : Kˣ, High a → Reg (a : K) (F-U) := by
  obtain ⟨U,inv,reg,deg,good⟩ := removeHigh G F High (fun a ha ξ hx =>
    highEqual F a ξ.val H (stable a ha) (stable _ hx) (small ξ))
  let c := -RatFunc.eval (RingHom.id K) 0 U
  refine ⟨U + emb (C c), ?_,reg.add (regPoly _ _),?_,?_,?_⟩
  · intro ξ
    rw [map_add,inv ξ]
    congr 1
    rw [rot,RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply,emb,
      RatFunc.num_algebraMap,RatFunc.denom_algebraMap,map_one,map_one,div_one]
    change emb ((C c).comp _) = emb (C c)
    rw [C_comp]
  · rw [RatFunc.eval_add _ _ (by exact reg) (by simp [emb])]
    change _ + RatFunc.eval (RingHom.id K) 0 (RatFunc.C c) = 0
    rw [RatFunc.eval_C]
    exact add_neg_cancel _
  · apply addDegree (D := 0) deg
    rw [emb,RatFunc.intDegree_polynomial,natDegree_C]
  · intro a ha
    rw [← sub_sub]
    exact (good a ha).sub (regPoly _ _)

theorem zeroSlopePull {ι : Type*} [Fintype ι] (G : Subgroup Kˣ) [Fintype G]
    (s : ι → ℕ) (P Q : ι → K[X]) (High : Kˣ → Prop) (H : Finset Kˣ)
    (test : ∀ a, High a → ∀ η ∈ H, ∀ i, η^(s i) = 1 ∨
      ((Q i).eval (((η*a : Kˣ) : K)^(s i)) ≠ 0 ∧ (Q i).eval ((a : K)^(s i)) ≠ 0))
    (small : ∀ ξ : G, let F := ∑ i, pull (s i) (P i) (Q i)
                      (rot ξ.val F-F).denom.natDegree < H.card) :
    ∃ U : RatFunc K, (∀ ξ : G, rot ξ.val U = U) ∧ Reg 0 U ∧
      RatFunc.eval (RingHom.id K) 0 U = 0 ∧ U.intDegree ≤ 0 ∧
      ∀ a : Kˣ, High a → Reg (a : K) ((∑ i, pull (s i) (P i) (Q i))-U) := by
  apply zeroSlope G _ High H _ small
  intro a ha η he
  apply sameSum
  intro i
  rcases test a ha η he i with h | ⟨u,v⟩
  · exact Or.inl (rotPull η _ h _ _)
  · right
    constructor <;> apply ofDvd (RatFunc.denom_div_dvd _ _) <;>
      rw [eval_comp,eval_pow,eval_X] <;> assumption
