import ArticleOne.I4Contacto
open Polynomial ArticleI.R2D1
noncomputable section
namespace I4Contacto
variable {K : Type*} [Field K]
def shift (a : Kˣ) := compRingHom (C (a : K)*X)
lemma shift_mul (a b : Kˣ) (P : K[X]) : shift a (shift b P) = shift (b*a) P := by
  change (P.comp _).comp _ = P.comp _
  simp [comp_assoc,mul_comp,mul_assoc]
lemma shift_inj (a : Kˣ) : Function.Injective (shift a) := by
  intro P Q e
  have t := congrArg (shift a⁻¹) e
  rw [shift_mul,shift_mul,mul_inv_cancel] at t
  change P.comp _ = Q.comp _ at t
  simpa using t

def rot (a : Kˣ) : RatFunc K →+* RatFunc K :=
  RatFunc.mapRingHom (shift a) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (shift_inj a))
lemma rot_mul (a b : Kˣ) (F : RatFunc K) : rot a (rot b F) = rot (b*a) F := by
  simp only [rot, RatFunc.coe_mapRingHom_eq_coe_map]
  rw [RatFunc.map_apply (shift b), RatFunc.map_apply_div, shift_mul, shift_mul,
    RatFunc.map_apply (shift (b*a))]
lemma regRot {a : Kˣ} {F : RatFunc K} (h : Reg (a : K) F) : Reg 1 (rot a F) := by
  rw [rot,RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply]
  apply ofDvd (RatFunc.denom_div_dvd _ _)
  change (F.denom.comp _).eval 1 ≠ 0
  simpa [Reg,eval_comp] using h

def Same (F : RatFunc K) (a b : Kˣ) := Reg 1 (rot a F - rot b F)
lemma Same.trans {F : RatFunc K} {a b c : Kˣ} (h : Same F a b) (k : Same F b c) :
    Same F a c := by
  unfold Same at *
  simpa using h.add k
lemma Same.symm {F : RatFunc K} {a b : Kˣ} (h : Same F a b) : Same F b a := by
  unfold Same at *
  simpa using (regPoly 1 (0 : K[X])).sub h

theorem highEqual (F : RatFunc K) (a ξ : Kˣ) (H : Finset Kˣ)
    (left : ∀ η ∈ H, Same F (η*a) a)
    (right : ∀ η ∈ H, Same F (η*(ξ*a)) (ξ*a))
    (small : (rot ξ F - F).denom.natDegree < H.card) : Same F (ξ*a) a := by
  classical
  by_contra ne
  let f := fun η : Kˣ => ((η*a : Kˣ) : K)
  apply RatFunc.denom_ne_zero (rot ξ F - F)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (H.image f)
  · intro y hy
    obtain ⟨η,hη,rfl⟩ := Finset.mem_image.mp hy
    by_contra h
    have r := regRot (a := η*a) (F := rot ξ F - F) h
    rw [map_sub,rot_mul,mul_left_comm ξ η] at r
    exact ne (((right η hη).symm.trans r).trans (left η hη))
  · rw [Finset.card_image_of_injOn]
    · exact small
    · intro x _ y _ e
      exact mul_right_cancel (Units.ext e : x*a = y*a)

def pull (s : ℕ) (P Q : K[X]) : RatFunc K :=
  emb (P.comp (X^s)) / emb (Q.comp (X^s))

lemma shiftPow (η : Kˣ) (s : ℕ) (h : η^s = 1) (P : K[X]) :
    shift η (P.comp (X^s)) = P.comp (X^s) := by
  change (P.comp _).comp _ = _
  rw [comp_assoc,pow_comp,X_comp,mul_pow,← map_pow, ← Units.val_pow_eq_pow_val, h]
  simp

lemma rotPull (η : Kˣ) (s : ℕ) (h : η^s = 1) (P Q : K[X]) :
    rot η (pull s P Q) = pull s P Q := by
  unfold pull rot emb
  rw [RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply_div,shiftPow η s h,shiftPow η s h]

variable {ι : Type*} [Fintype ι]
lemma sameSum (F : ι → RatFunc K) (a η : Kˣ)
    (test : ∀ i, rot η (F i) = F i ∨ (Reg ((η*a : Kˣ) : K) (F i) ∧ Reg (a : K) (F i))) :
    Same (∑ i, F i) (η*a) a := by
  unfold Same
  rw [map_sum,map_sum,← Finset.sum_sub_distrib]
  apply regSum
  intro i
  rcases test i with e | ⟨h,k⟩
  · rw [← rot_mul,e,sub_self]
    simp [Reg]
  · exact (regRot h).sub (regRot k)

theorem highPull (s : ι → ℕ) (P Q : ι → K[X]) (a ξ : Kˣ) (H : Finset Kˣ)
    (test : ∀ b : Kˣ, b = a ∨ b = ξ*a → ∀ η ∈ H, ∀ i, η^(s i) = 1 ∨
      ((Q i).eval (((η*b : Kˣ) : K)^(s i)) ≠ 0 ∧ (Q i).eval ((b : K)^(s i)) ≠ 0))
    (small : let F := ∑ i, pull (s i) (P i) (Q i)
             (rot ξ F - F).denom.natDegree < H.card) :
    Same (∑ i, pull (s i) (P i) (Q i)) (ξ*a) a := by
  have inv (b : Kˣ) (hb : b = a ∨ b = ξ*a) (η : Kˣ) (he : η ∈ H) :
      Same (∑ i, pull (s i) (P i) (Q i)) (η*b) b := by
    apply sameSum
    intro i
    rcases test b hb η he i with h | ⟨u,v⟩
    · exact Or.inl (rotPull η _ h _ _)
    · right
      constructor <;> apply ofDvd (RatFunc.denom_div_dvd _ _) <;>
        rw [eval_comp,eval_pow,eval_X] <;> assumption
  exact highEqual _ a ξ H (inv a (.inl rfl)) (inv _ (.inr rfl)) small
