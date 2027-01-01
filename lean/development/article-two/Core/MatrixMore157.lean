import Core.Matrix157
noncomputable section
namespace II157
open Polynomial
variable {K : Type} [Field K] {R : Subring K}

theorem step (P : Polynomial R) (p : P.Monic) (a i : Fin P.natDegree)
    (hi : i.val+1 < P.natDegree) :
    mulX P a i = if i.val+1 = a.val then 1 else 0 := by
  unfold mulX
  rw [← pow_succ', (modByMonic_eq_self_iff p).mpr,coeff_X_pow]
  · simp only [eq_comm (a := a.val)]
  rw [degree_X_pow,degree_eq_natDegree p.ne_zero]
  exact_mod_cast hi

theorem last (P : Polynomial R) (p : P.Monic) (a i : Fin P.natDegree)
    (hi : i.val+1 = P.natDegree) :
    mulX P a i = -P.coeff a.val := by
  have eq : (X^P.natDegree : Polynomial R) %ₘ P = X^P.natDegree - P := by
    apply (div_modByMonic_unique 1 _ p ?_).2
    refine ⟨by simp, degree_sub_lt_right ?_ p.ne_zero ?_⟩
    · rw [degree_X_pow,degree_eq_natDegree p.ne_zero]
    · rw [leadingCoeff_X_pow,p.leadingCoeff]
  unfold mulX
  rw [← pow_succ',hi,eq,coeff_sub,coeff_X_pow,ite_eq_right a.isLt.ne,zero_sub]

theorem reduction (P : Polynomial R) (p : P.Monic) {F : Type} [Field F]
    (ρ : R →+* F) (h : P.map ρ = X^P.natDegree) (a i : Fin P.natDegree) :
    ρ (mulX P a i) = if i.val+1 = a.val then 1 else 0 := by
  by_cases hi : i.val+1 < P.natDegree
  · rw [step P p a i hi]; split <;> simp
  rw [last P p a i (by omega),map_neg,← coeff_map,h,coeff_X_pow,
      ite_eq_right a.isLt.ne,neg_zero,ite_eq_right (by omega)]

theorem invertibleX (P : Polynomial R) (p : P.Monic) (p0 : 0 < P.natDegree)
    (h : IsUnit (P.coeff 0)) : IsUnit (Matrix.of (mulX P)) := by
  let z : Fin P.natDegree := ⟨0,p0⟩
  let t : Fin P.natDegree := ⟨P.natDegree - 1,by omega⟩
  let D : Matrix (Fin P.natDegree) (Fin P.natDegree) R := 1
  let b (r a : Fin P.natDegree) : R := if r.val + 1 = a.val then 1 else 0
  let s (r : Fin P.natDegree) := ∑ a ∈ Finset.univ.erase z, b r a * mulX P a t
  let B : Matrix (Fin P.natDegree) (Fin P.natDegree) R := Matrix.of fun r a =>
    if a = z then (s r - D r t) * ↑h.unit⁻¹ else b r a
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Matrix.isUnit_det_of_left_inverse (B := B)
  apply Matrix.ext
  intro r i
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  by_cases hi : i.val + 1 < P.natDegree
  · let j : Fin P.natDegree := ⟨i.val + 1,hi⟩
    rw [Finset.sum_eq_single j]
    · simp [step P p j i hi,B,b,j,Matrix.one_apply,Fin.ext_iff,z]
    · intro a _ ha
      rw [step P p a i hi,ite_eq_right (fun he => ha (Fin.ext he.symm)),mul_zero]
    · simp
  have ht : i = t := Fin.ext (by dsimp [t]; omega)
  subst i
  have hs : (∑ a ∈ Finset.univ.erase z, B r a * mulX P a t) = s r := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [B,(Finset.mem_erase.mp ha).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z),hs,last P p z t (by dsimp [t]; omega)]
  change s r + B r z * (-P.coeff 0) = D r t
  simp only [B,Matrix.of_apply,↓reduceIte,mul_neg,mul_assoc,h.val_inv_mul,mul_one]
  ring

end II157
