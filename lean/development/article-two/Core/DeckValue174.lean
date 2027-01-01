import Core.Deck174
import Mathlib.RingTheory.Valuation.Basic
noncomputable section
namespace II174.Values
open Polynomial IntermediateField
variable {C Ω Γ : Type} [Field C] [Field Ω] [Algebra C Ω]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ)
    (hC : ∀ c : C, c ≠ 0 → v (algebraMap C Ω c) = 1) (t : Ω)
    (tn : t ≠ 0) (ht : v t < 1)

include hC ht in
theorem bound (P : Polynomial C) : v (aeval t P) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
    by_cases h : c = 0
    · simp [h]
    rw [hC c h,one_mul]
    exact pow_le_one₀ zero_le ht.le

include hC ht in
theorem unit (P : Polynomial C) (h : P.eval 0 ≠ 0) : v (aeval t P) = 1 := by
  rw [← coeff_zero_eq_eval_zero] at h
  rw [← P.X_mul_divX_add,map_add,map_mul,aeval_X,aeval_C]
  have lt : v (t * aeval t P.divX) < v (algebraMap C Ω (P.coeff 0)) := by
    rw [hC _ h,map_mul]
    exact (mul_le_mul_of_nonneg_left (bound v hC t ht _) zero_le).trans_lt (by simpa using ht)
  rw [v.map_add_eq_of_lt_right lt,hC _ h]

include hC ht in
theorem poly (P : Polynomial C) (h : P ≠ 0) :
    v (aeval t P) = (v t)^(P.rootMultiplicity 0) := by
  obtain ⟨Q,hQ,hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h 0
  have hn : Q.eval 0 ≠ 0 := mt dvd_iff_isRoot.mpr hq
  conv => lhs; rw [hQ]
  rw [map_zero,sub_zero,map_mul,map_pow,aeval_X,map_mul,map_pow,unit v hC t ht Q hn,mul_one]

include hC tn ht in
theorem value (u : Ω) (hu : u ∈ C⟮t⟯) (un : u ≠ 0) :
    ∃ k : ℤ, v u = (v t)^k := by
  obtain ⟨P,Q,rfl⟩ := (mem_adjoin_simple_iff C u).mp hu
  have pn : P ≠ 0 := by intro h; simp [h] at un
  have qn : Q ≠ 0 := by intro h; simp [h] at un
  have vn : v t ≠ 0 := (map_ne_zero v).mpr tn
  refine ⟨(P.rootMultiplicity 0 : ℤ) - (Q.rootMultiplicity 0 : ℤ),?_⟩
  rw [map_div₀,poly v hC t ht P pn,poly v hC t ht Q qn,zpow_sub₀ vn,zpow_natCast,zpow_natCast]

include hC ht in
theorem scale (σ : Ω ≃ₐ[C] Ω) {q : ℕ} (hq : 0 < q)
    (e : v (σ t) = (v t)^q) (u : Ω) (hu : u ∈ C⟮t⟯) :
    v (σ u) = (v u)^q := by
  have lt : v (σ t) < 1 := by rw [e]; exact pow_lt_one₀ zero_le ht hq.ne'
  have act (P : Polynomial C) : v (σ (aeval t P)) = v (aeval t P)^q := by
    by_cases h : P = 0
    · simp [h,hq.ne']
    have H : σ (aeval t P) = aeval (σ t) P := by
      change σ.toAlgHom _ = _
      rw [aeval_algHom_apply]; rfl
    rw [H,poly v hC (σ t) lt _ h,poly v hC t ht _ h,e,← pow_mul,← pow_mul,mul_comm q]
  obtain ⟨P,Q,rfl⟩ := (mem_adjoin_simple_iff C u).mp hu
  rw [map_div₀,map_div₀,map_div₀,act,act,div_pow]
end II174.Values
