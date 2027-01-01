import Mathlib

/-!
# Run 192 · roots near a point in a valued algebraically closed field

Corte.md (round 188), the root count: `P ∈ Ω[B]` with integral coefficients, one of them a
unit, `α` integral, `v(P(α)) < 1`. Then some root `β` has `v(α − β)^N ≤ v(P(α))` for any
`N ≥ deg P`.

Proof. Over `V`, `X − β = s_β · f_β` with `f_β = X − β` (`β ∈ V`) or `1 − β⁻¹X` (`β ∉ V`),
so `P = c' · G` with `G = ∏ f_β ∈ Polynomial V`. Modulo the maximal ideal `G` is monic, so `c'` is
integral; the unit coefficient of `P` makes it a unit. At `α`, the factors `1 − β⁻¹α` are
units, so `v(P(α)) = ∏_{β ∈ V} v(α − β)`; take the nearest root.
-/

noncomputable section

namespace A192

open Polynomial

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)

lemma inv_mem_of_big {β : Ω} (h : ¬V.valuation β ≤ 1) : β⁻¹ ∈ V := by
  push Not at h
  rw [← V.valuation_le_one_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ h.le

/-- The integral factor attached to a root. -/
def fac (β : Ω) : Polynomial V :=
  if h : V.valuation β ≤ 1 then X - C ⟨β, (V.valuation_le_one_iff β).mp h⟩
  else 1 - C ⟨β⁻¹, inv_mem_of_big V h⟩ * X

/-- The scalar attached to a root. -/
def sca (β : Ω) : Ω := if V.valuation β ≤ 1 then 1 else -β

lemma X_sub_C_eq (β : Ω) : (X - C β : Polynomial Ω) = C (sca V β) * (fac V β).map V.subtype := by
  unfold sca fac
  split_ifs with h
  · simp
  · have hβ : β ≠ 0 := by
      rintro rfl; simp at h
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp only [ValuationSubring.coe_subtype]
    rw [show -β * β⁻¹ = -1 by field_simp]
    simp only [C_neg, C_1]
    ring

lemma residue_fac_monic (β : Ω) :
    ((fac V β).map (IsLocalRing.residue V)).Monic := by
  unfold fac
  split_ifs with h
  · simp only [Polynomial.map_sub, map_X, map_C]
    exact monic_X_sub_C _
  · have h' := h
    push Not at h'
    have hm : (⟨β⁻¹, inv_mem_of_big V h⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]
      show V.valuation β⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h'
    have h0 : IsLocalRing.residue V ⟨β⁻¹, inv_mem_of_big V h⟩ = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hm
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X, h0,
      C_0, zero_mul, sub_zero]
    exact monic_one

lemma eval_fac_unit (β α : Ω) (hα : V.valuation α ≤ 1) (hβ : ¬V.valuation β ≤ 1) :
    V.valuation (((fac V β).map V.subtype).eval α) = 1 := by
  unfold fac
  rw [dif_neg hβ]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X,
    eval_sub, eval_one, eval_mul, eval_C, eval_X, ValuationSubring.coe_subtype]
  push Not at hβ
  refine Valuation.map_one_sub_of_lt _ ?_
  rw [map_mul, map_inv₀]
  calc (V.valuation β)⁻¹ * V.valuation α ≤ (V.valuation β)⁻¹ * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hβ

lemma eval_fac_small (β α : Ω) (hβ : V.valuation β ≤ 1) :
    ((fac V β).map V.subtype).eval α = α - β := by
  unfold fac
  rw [dif_pos hβ]
  simp

/-- **The root count.** -/
theorem root_near [IsAlgClosed Ω] (P : Polynomial Ω) (hP : ∀ k, V.valuation (P.coeff k) ≤ 1)
    (hu : ∃ k, V.valuation (P.coeff k) = 1) (α : Ω) (hα : V.valuation α ≤ 1) {N : ℕ}
    (hN : P.natDegree ≤ N) (hlt : V.valuation (P.eval α) < 1) :
    ∃ β ∈ P.roots, V.valuation (α - β) ≤ 1 ∧ V.valuation (α - β) ^ N ≤ V.valuation (P.eval α) := by
  classical
  set v := V.valuation
  have hP0 : P ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hu
    simp at hk
  set s := P.roots
  have hsplit : C P.leadingCoeff * (s.map fun β => X - C β).prod = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C
      IsAlgClosed.card_roots_eq_natDegree
  set c' : Ω := P.leadingCoeff * (s.map (sca V)).prod with hc'
  set G : Polynomial V := (s.map (fac V)).prod with hG
  have hPG : P = C c' * G.map V.subtype := by
    rw [← hsplit, hc', hG, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [show (fun β => X - C β : Ω → Polynomial Ω) =
      fun β => C (sca V β) * (fac V β).map V.subtype from funext (X_sub_C_eq V)]
    rw [Multiset.prod_map_mul, C_mul, mul_assoc, ← Multiset.prod_hom' s (C : Ω →+* Polynomial Ω)]
    rfl
  have hcoef : ∀ k, P.coeff k = c' * (G.coeff k : Ω) := by
    intro k
    rw [hPG, coeff_C_mul, coeff_map]
    rfl
  -- `G` is monic modulo the maximal ideal
  have hGm : (G.map (IsLocalRing.residue V)).Monic := by
    rw [hG, Polynomial.map_multiset_prod, Multiset.map_map]
    exact monic_multiset_prod_of_monic _ _ fun β _ => residue_fac_monic V β
  set n0 := (G.map (IsLocalRing.residue V)).natDegree
  have hGu : IsUnit (G.coeff n0) := by
    have h1 : IsLocalRing.residue V (G.coeff n0) = 1 := by
      rw [← coeff_map]; exact hGm
    by_contra hnu
    have : IsLocalRing.residue V (G.coeff n0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hnu
    rw [this] at h1
    exact zero_ne_one h1
  have hGv : ∀ k, v (G.coeff k : Ω) ≤ 1 := fun k => (V.valuation_le_one (G.coeff k))
  have hGv0 : v (G.coeff n0 : Ω) = 1 := (V.valuation_eq_one_iff _).mp hGu
  -- `c'` is a unit
  have hc1 : v c' = 1 := by
    have hle : v c' ≤ 1 := by
      have := hP n0
      rwa [hcoef, map_mul, hGv0, mul_one] at this
    by_contra hne
    have hlt' : v c' < 1 := lt_of_le_of_ne hle hne
    obtain ⟨k, hk⟩ := hu
    rw [hcoef, map_mul] at hk
    have : v c' * v (G.coeff k : Ω) < 1 :=
      lt_of_lt_of_le (mul_lt_one_of_lt_of_le hlt' (hGv k)) le_rfl
    exact absurd hk (ne_of_lt this)
  -- evaluation
  set S := s.filter fun β => v β ≤ 1 with hS
  have heval : v (P.eval α) = (S.map fun β => v (α - β)).prod := by
    rw [hPG, eval_mul, eval_C, map_mul, hc1, one_mul, hG, Polynomial.map_multiset_prod,
      eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
      Multiset.map_map]
    rw [← Multiset.filter_add_not (fun β => v β ≤ 1) s, Multiset.map_add, Multiset.prod_add]
    simp only [Function.comp_def]
    have hbig : ((s.filter fun β => ¬v β ≤ 1).map
        (fun β => v (((fac V β).map V.subtype).eval α))).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
      exact eval_fac_unit V β α hα (Multiset.mem_filter.mp hβ).2
    rw [hbig, mul_one]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β hβ => ?_)
    rw [eval_fac_small V β α (Multiset.mem_filter.mp hβ).2]
  -- the nearest small root
  rcases Multiset.empty_or_exists_mem S with hS0 | ⟨β0, hβ0⟩
  · rw [heval, hS0, Multiset.map_zero, Multiset.prod_zero] at hlt
    exact absurd hlt (lt_irrefl 1)
  obtain ⟨β, hβS, hmin⟩ := S.toFinset.exists_min_image (fun β => v (α - β))
    ⟨β0, Multiset.mem_toFinset.mpr hβ0⟩
  have hβS' := Multiset.mem_toFinset.mp hβS
  have hβ1 : v (α - β) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (v.map_add _ _).trans (max_le hα ?_)
    rw [Valuation.map_neg]; exact (Multiset.mem_filter.mp hβS').2
  refine ⟨β, (Multiset.mem_filter.mp hβS').1, hβ1, ?_⟩
  rw [heval]
  have hcard : Multiset.card (S.map fun β => v (α - β)) ≤ N := by
    rw [Multiset.card_map]
    exact (Multiset.card_le_card (Multiset.filter_le _ s)).trans
      ((card_roots' P).trans hN)
  calc v (α - β) ^ N ≤ v (α - β) ^ Multiset.card (S.map fun β => v (α - β)) :=
        pow_le_pow_right_of_le_one' hβ1 hcard
    _ ≤ _ := Multiset.pow_card_le_prod fun x hx => by
        obtain ⟨β', hβ', rfl⟩ := Multiset.mem_map.mp hx
        exact hmin β' (Multiset.mem_toFinset.mpr hβ')

end A192
