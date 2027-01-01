import Core.Return161
namespace II162
open Polynomial

theorem extendOne {A E : Type} [CommRing A] [Field E] (S : Subring A) (τ : A →+* A)
    (stable : ∀ a ∈ S, τ a ∈ S) (x : A) (u v : A) (hu : u ∈ S) (hv : v ∈ S)
    (aff : τ x = u*x+v) (f g : A →+* E) (unit : g u ≠ 0)
    (prev : ∀ a ∈ S, f a = 0 → g a = 0) (source : ∀ a, f a = 0 → f (τ a) = 0)
    (dest : ∀ a, g (τ a) = 0 ↔ f a = 0) :
    ∀ a ∈ S ⊔ Subring.closure {x}, f a = 0 → g a = 0 := by
  let e := eval₂RingHom S.subtype x
  have ec (c : S) : e (C c) = c.val := by simp [e]
  have sub : S ⊔ Subring.closure {x} ≤ e.range := by
    refine sup_le (fun a ha => ⟨C ⟨a,ha⟩,ec _⟩) (Subring.closure_le.mpr ?_)
    rintro a (rfl : a = x)
    exact ⟨X,by simp [e]⟩
  let t := (τ.comp S.subtype).codRestrict S (fun a => stable a a.property)
  let U : S := ⟨u,hu⟩
  let V : S := ⟨v,hv⟩
  let L : Polynomial S := C U * X + C V
  have Lu : U ≠ 0 := fun h => unit (by rw [show u = 0 from congrArg Subtype.val h,map_zero])
  have : Nontrivial S := ⟨U,0,Lu⟩
  have ld : L.natDegree = 1 := by unfold L; rw [natDegree_add_C,natDegree_C_mul_X _ Lu]
  have lc : L.leadingCoeff = U := by
    rw [leadingCoeff,ld]
    simp [L]
  have ev (P : Polynomial S) : e ((P.map t).comp L) = τ (e P) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add,add_comp,map_add,hp,hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [e,L,t,U,V,aff,eval₂_pow]; rfl
  intro a ha
  obtain ⟨P,rfl⟩ := sub ha
  clear ha
  induction P using WellFounded.induction (measure (fun p : Polynomial S => p.natDegree)).wf with
  | h P ih =>
    intro H
    by_cases hz : P.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hz,ec] at H ⊢
      exact prev _ (P.coeff 0).property H
    have elim (Q : Polynomial S) (hd : Q.natDegree ≤ P.natDegree)
        (ng : g (↑(Q.coeff P.natDegree) : A) ≠ 0)
        (hf : f (↑P.leadingCoeff : A) * f (e Q) = 0)
        (hg : g (↑P.leadingCoeff : A) * g (e Q) = 0) : g (e P) = 0 := by
      let R := C (Q.coeff P.natDegree) * P - C P.leadingCoeff * Q
      have le : R.natDegree ≤ P.natDegree := (natDegree_sub_le _ _).trans
        (max_le (natDegree_C_mul_le _ _) ((natDegree_C_mul_le _ _).trans hd))
      have he : R.coeff P.natDegree = 0 := by
        unfold R; rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_natDegree,mul_comm,sub_self]
      have lt : R.natDegree < P.natDegree := by
        apply lt_of_le_of_ne le
        intro eq
        rw [← eq,coeff_natDegree,leadingCoeff_eq_zero] at he
        exact hz (eq.symm.trans (by rw [he,natDegree_zero]))
      have r := ih R lt (by simp only [R,map_sub,map_mul,ec,H,hf,mul_zero,sub_zero])
      simp only [R,map_sub,map_mul,ec,hg,sub_zero] at r
      exact (mul_eq_zero.mp r).resolve_left ng
    by_cases z : f (↑P.leadingCoeff : A) = 0
    · apply elim (X ^ P.natDegree)
      · rw [natDegree_X_pow]
      · simp
      · rw [z,zero_mul]
      · rw [prev _ P.leadingCoeff.property z,zero_mul]
    have nz : g (↑(t P.leadingCoeff) : A) ≠ 0 := mt (dest _).mp z
    have de := natDegree_map_of_leadingCoeff_ne_zero (p := P) t
      (show t P.leadingCoeff ≠ 0 from fun eq => nz (by rw [eq];simp))
    apply elim ((P.map t).comp L)
    · exact natDegree_comp_le.trans (by rw [de,ld,mul_one])
    · have eq := coeff_comp_degree_mul_degree (p := P.map t) (q := L) (by rw [ld];decide)
      rw [leadingCoeff,de,ld,mul_one,coeff_map,coeff_natDegree,lc] at eq
      rw [eq,Subring.coe_mul,Subring.coe_pow,map_mul,map_pow]
      exact mul_ne_zero nz (pow_ne_zero _ unit)
    · rw [ev,source _ H,mul_zero]
    · rw [ev,(dest _).mpr H,mul_zero]

end II162
