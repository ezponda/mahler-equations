import Core.Lowest144
namespace II145
open Polynomial II131 II140 II143 II144
variable {K : Type} [Field K] [Infinite K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {a b : K} {σ : K ≃+* K} {P Q J : K[X]}
omit [Infinite K] [CharP K p] in
theorem top (x : Pair σ (block p a b) J P Q) (hb : b ≠ 0) :
    P.leadingCoeff * (block p a b).leadingCoeff ^ P.natDegree =
    J.leadingCoeff * (σ P.leadingCoeff)^p := by
  have E := congrArg leadingCoeff x.e
  have D := congrArg natDegree x.e
  rw [natDegree_comp,natDegree_comp,degBlock _ hb,tw,natDegree_map_eq_of_injective σ.injective,mul_comm] at D
  have pos := x.left.positive (nonzero x.lp)
  have deg := Nat.eq_of_mul_eq_mul_right pos D.symm
  have d : (tw σ P).natDegree = P.natDegree := natDegree_map_eq_of_injective σ.injective _
  rw [leadingCoeff_comp (by rw [degBlock _ hb]; exact hp.out.ne_zero),
    leadingCoeff_comp (by rw [d]; exact pos.ne'),deg] at E
  have t : (tw σ P).leadingCoeff = σ P.leadingCoeff := by
    rw [← coeff_natDegree,d,tw,coeff_map,coeff_natDegree]; rfl
  rwa [t] at E
omit [Infinite K] [CharP K p] in
theorem upper (x : Pair σ (block p a b) J P Q) (hb : b ≠ 0)
    (d : Q.natDegree = P.natDegree) :
    Q.leadingCoeff / P.leadingCoeff = (σ (Q.leadingCoeff / P.leadingCoeff))^p := by
  have y : Pair σ (block p a b) J Q P := ⟨x.target,x.right,x.left,x.lq,x.lp,x.f,x.e⟩
  have E := top y hb
  rw [d] at E
  have pn := leadingCoeff_ne_zero.mpr (nonzero x.lp)
  have bn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
    (show 0 < (block p a b).natDegree by rw [degBlock _ hb]; exact hp.out.pos))
  rw [map_div₀,div_pow,div_eq_div_iff pn (pow_ne_zero _ ((map_ne_zero_iff σ σ.injective).mpr pn))]
  apply mul_left_cancel₀ (pow_ne_zero P.natDegree bn)
  linear_combination (σ P.leadingCoeff)^p * E - (σ Q.leadingCoeff)^p * top x hb
theorem rigid (x : Pair σ (block p a b) J P Q) (ha : a ≠ 0) (hb : b ≠ 0)
    (test : Test σ a)
    (torsion : ∀ t : K, t ≠ 0 → σ t = t → ∃ n : ℕ, 0 < n ∧ t^n = 1)
    (res : ∀ v : K, v = (σ v)^p → σ v = v) :
    ∃ c : K, c ≠ 0 ∧ c^p = c ∧ σ c = c ∧ Q = C c * P := by
  have d := sameDegree x ha hb test torsion
  let c := Q.leadingCoeff / P.leadingCoeff
  have cn : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr (nonzero x.lq))
    (leadingCoeff_ne_zero.mpr (nonzero x.lp))
  have sc := res c (upper x hb d)
  have cp : c^p = c := by rw [← sc]; exact (upper x hb d).symm.trans sc.symm
  refine ⟨c,cn,cp,sc,?_⟩
  let F := Q - C c * P
  have f : AdditiveEval F := x.right.minus (by
    intro u v; simp only [eval_mul,eval_C,x.left u v,mul_add])
  have e : F.comp (block p a b) = J.comp (tw σ F) := by
    have comm (Z : K[X]) : J.comp (C c * Z) = C c * J.comp Z := by
      rw [shape x hb]
      simp only [block,add_comp,mul_comp,C_comp,X_comp,pow_comp,mul_pow,← map_pow,cp]
      ring
    have r : tw σ F = tw σ Q - C c * tw σ P := by
      unfold F tw
      simp only [Polynomial.map_sub,Polynomial.map_mul,map_C]
      rw [show σ.toRingHom c = c from sc]
    rw [r,x.target.rightSub,comm,← x.e,← x.f]
    unfold F
    rw [sub_comp,mul_comp,C_comp]
  apply sub_eq_zero.mp
  by_cases z : F.coeff 1 = 0
  · exact inject x ha hb test f e z
  have y : Pair σ (block p a b) J P F := ⟨x.target,x.left,f,x.lp,z,x.e,e⟩
  have deg := sameDegree y ha hb test torsion
  have h := coeff_natDegree (p := F)
  rw [deg] at h
  have hz : F.coeff P.natDegree = 0 := by
    unfold F c
    rw [coeff_sub,coeff_C_mul,← d,coeff_natDegree,d,coeff_natDegree,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (nonzero x.lp)),sub_self]
  exact leadingCoeff_eq_zero.mp (h.symm.trans hz)
