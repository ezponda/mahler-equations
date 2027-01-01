import Core.TwoStable174
open Polynomial
namespace II174
open IntermediateField
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω] {t : Ω}

/-- A rational function in t^d cannot be t, even for inseparable d > 1. -/
theorem powerGenerator (ht : Transcendental C t) {d : ℕ} (hd : 0 < d)
    (h : t ∈ IntermediateField.adjoin C ({t^d} : Set Ω)) : d = 1 := by
  obtain ⟨P,Q,E⟩ := (IntermediateField.mem_adjoin_simple_iff C t).mp h
  have ht0 : t ≠ 0 := by
    intro e
    apply ht
    rw [e]
    exact isAlgebraic_zero
  have den : aeval (t^d) Q ≠ 0 := by
    intro e
    apply ht0
    rw [E,e,div_zero]
  have eq : expand C d Q * X = expand C d P := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,aeval_X,expand_eq_comp_X_pow,expand_eq_comp_X_pow,aeval_comp,aeval_comp,
      map_pow,aeval_X,mul_comm]
    exact (eq_div_iff den).mp E
  obtain ⟨m,hm⟩ := support_nonempty.mpr (show Q ≠ 0 by intro h;rw [h,map_zero] at den;exact den rfl)
  have e := congrArg (fun p : Polynomial C => p.coeff (d*m+1)) eq
  rw [coeff_mul_X,coeff_expand_mul' hd,coeff_expand hd] at e
  split at e
  · next h =>
    have H := Nat.dvd_sub h (dvd_mul_right d m)
    exact Nat.eq_one_of_dvd_one (by simpa using H)
  · exact (mem_support_iff.mp hm e).elim

theorem finalGcd [IsAlgClosed C] (x y t : Ω) (hx : Transcendental C x)
    (σ : Ω ≃ₐ[C] Ω) {q e : ℕ} (move : σ x = x^q)
    (stable : y ∈ IntermediateField.adjoin C ({x,σ y} : Set Ω))
    (_hq : 2 ≤ q) (he : 0 < e) (ht : t^e = x)
    (gen : IntermediateField.adjoin C ({x,y} : Set Ω) =
      IntermediateField.adjoin C ({t} : Set Ω)) :
    Nat.Coprime e q ∧ ∃ ξ : C, σ t = algebraMap C Ω ξ*t^q ∧ ξ^e=1 := by
  have trans : Transcendental C t := by
    intro alg
    exact hx (ht ▸ alg.pow e)
  have tn : t ≠ 0 := by intro h;apply trans;rw [h];exact isAlgebraic_zero
  let z := σ t / t^q
  have zn : z^e = 1 := by
    unfold z
    rw [div_pow,← map_pow,← pow_mul,mul_comm q e,pow_mul,ht,move]
    exact div_self (pow_ne_zero _ (ht ▸ pow_ne_zero e tn))
  have zr : z ∈ (algebraMap C Ω).range := by
    have ne : (X^e-1 : Polynomial C) ≠ 0 := by
      intro h
      have E := congrArg natDegree (sub_eq_zero.mp h)
      rw [natDegree_X_pow,natDegree_one] at E
      exact he.ne' E
    exact (IsAlgClosed.splits _).mem_range_of_isRoot ne (i := algebraMap C Ω)
      (x := z) (by simp [Polynomial.IsRoot,zn])
  obtain ⟨ξ,eq⟩ := zr
  have tw : σ t = algebraMap C Ω ξ*t^q := by
    rw [eq]; exact (div_mul_cancel₀ _ (pow_ne_zero q tn)).symm
  refine ⟨?_,ξ,tw,(algebraMap C Ω).injective (by rw [map_pow,eq,zn,map_one])⟩
  let d := e.gcd q
  let L := IntermediateField.adjoin C ({t^d} : Set Ω)
  have mem (r : ℕ) (h : d ∣ r) : t^r ∈ L := by
    obtain ⟨a,rfl⟩ := h
    rw [pow_mul]
    exact pow_mem (mem_adjoin_simple_self _ _) a
  have xm : x ∈ L := ht ▸ mem e (Nat.gcd_dvd_left _ _)
  have sm : σ t ∈ L := by
    rw [tw]
    exact L.mul_mem (L.algebraMap_mem _) (mem q (Nat.gcd_dvd_right _ _))
  have sy : σ y ∈ L := by
    have ym : y ∈ IntermediateField.adjoin C ({t} : Set Ω) := by
      rw [← gen];exact IntermediateField.subset_adjoin _ _ (by simp)
    obtain ⟨P,Q,h⟩ := (mem_adjoin_simple_iff C y).mp ym
    have incl (P : Polynomial C) : aeval (σ t) P ∈ L := by
      induction P using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
        exact L.mul_mem (L.algebraMap_mem _) (pow_mem sm n)
    rw [h,map_div₀,← aeval_algHom_apply,← aeval_algHom_apply]
    exact L.div_mem (incl _) (incl _)
  have yl : y ∈ L := by
    have le : IntermediateField.adjoin C ({x,σ y} : Set Ω) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | h)
      · exact xm
      · rw [Set.mem_singleton_iff.mp h]; exact sy
    exact le stable
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply powerGenerator trans (Nat.gcd_pos_of_pos_left q he)
  have le : IntermediateField.adjoin C ({x,y} : Set Ω) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | h)
    · exact xm
    · rw [Set.mem_singleton_iff.mp h]; exact yl
  rw [gen] at le
  exact le (mem_adjoin_simple_self _ _)

end II174
