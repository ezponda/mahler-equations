import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Core.Eigen174
noncomputable section
namespace II174.Orbit
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Classical
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]

variable {x y : Ω} {z : C} {D : ℕ}

theorem chartMap (τ : Ω ≃ₐ[C] Ω) (tx : τ x = algebraMap C Ω z*x)
    (hy : IsIntegral (chart C x) y) : IsIntegral (chart C x) (τ y) := by
  let R := chart C x
  have H (a : R) : τ a.val ∈ R := by
    have h : R ≤ R.comap τ.toAlgHom := by
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff]
      change τ x ∈ R
      rw [tx]
      exact mul_mem (R.algebraMap_mem _) (Algebra.self_mem_adjoin_singleton C x)
    exact h a.property
  let f : R →+* R := (τ.toRingEquiv.toRingHom.comp R.val.toRingHom).codRestrict R H
  exact IsIntegral.map_of_comp_eq f τ.toRingEquiv.toRingHom rfl hy

theorem stability (τ : Ω ≃ₐ[C] Ω) (tx : τ x = algebraMap C Ω z*x) (zn : z ≠ 0)
    (b : Bounded C x D y) : Bounded C x D (τ y) := by
  refine ⟨chartMap τ tx b.1,?_⟩
  have E : τ x⁻¹ = algebraMap C Ω z⁻¹*x⁻¹ := by rw [map_inv₀,tx,mul_inv,map_inv₀]
  have h := (chartMap τ E b.2).smul (z^D)
  rw [Algebra.smul_def,map_mul,map_pow,map_pow,E,map_inv₀,mul_pow,inv_pow] at h
  have nz := (_root_.map_ne_zero (algebraMap C Ω)).mpr zn
  convert h using 1
  rw [inv_pow]
  field_simp

theorem stableSum (τ : Ω ≃ₐ[C] Ω) (tx : τ x = algebraMap C Ω z*x) (zn : z ≠ 0)
    (b : Bounded C x D y) (a : ℕ → C) (Q : ℕ) :
    Bounded C x D (∑ i ∈ Finset.range Q, algebraMap C Ω (a i) * (τ^i) y) := by
  have H (i : ℕ) : Bounded C x D ((τ^i) y) := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ']; exact stability τ tx zn ih
  constructor
  · exact IsIntegral.sum _ fun i _ => by rw [← Algebra.smul_def];exact (H i).1.smul _
  · rw [Finset.mul_sum]
    apply IsIntegral.sum
    intro i _
    rw [mul_left_comm,← Algebra.smul_def]
    exact (H i).2.smul _

theorem miniLe [Algebra.IsIntegral C⟮x⟯ Ω] {v : Ω}
    (hv : v ∈ C⟮x,y⟯) : (mini C⟮x⟯ v).natDegree ≤ (mini C⟮x⟯ y).natDegree := by
  rw [← adjoin_simple_adjoin_simple] at hv
  have H : C⟮x⟯⟮v⟯ ≤ C⟮x⟯⟮y⟯ := adjoin_simple_le_iff.mpr hv
  have a : IsIntegral C⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have b : IsIntegral C⟮x⟯ v := Algebra.IsIntegral.isIntegral v
  let := adjoin.finiteDimensional a
  simp only [mini,natDegree_map,← adjoin.finrank a,← adjoin.finrank b]
  exact LinearMap.finrank_le_finrank_of_injective (f:=(inclusion H).toLinearMap) (inclusion H).injective

theorem primitive (F : IntermediateField C Ω) {t : Ω} (tn : t ≠ 0)
    {M : ℕ} (hm : 0 < M) (H : t^M ∈ F) :
    ∃ r : ℕ, 0 < r ∧ t^r ∈ F ∧ ∀ k : ℕ, t^k ∈ F → r ∣ k := by
  have ex : ∃ n : ℕ, 0 < n ∧ t^n ∈ F := ⟨_,hm,H⟩
  let r := Nat.find ex
  obtain ⟨pos,hr⟩ := Nat.find_spec ex
  refine ⟨r,pos,hr,fun k h => Nat.dvd_of_mod_eq_zero ?_⟩
  have h' : t^(k%r) ∈ F := by
    have hh := div_mem h (pow_mem hr (k/r))
    rwa [← pow_mul,div_eq_mul_inv,← pow_sub₀ t tn (Nat.mul_div_le k r),← Nat.mod_eq_sub_mul_div] at hh
  exact Nat.eq_zero_of_not_pos fun p => (Nat.mod_lt k pos).not_ge (Nat.find_min' ex ⟨p,h'⟩)

theorem root [IsAlgClosed C] {Q : ℕ} (qn : (Q:C) ≠ 0) : ∃ z : C, IsPrimitiveRoot z Q := by
  let : NeZero (Q:C) := ⟨qn⟩
  have qp : Q ≠ 0 := by rintro rfl; simp at qn
  obtain ⟨z,h⟩ := IsAlgClosed.exists_root (cyclotomic Q C) (by
    intro e
    have H : (cyclotomic Q C).natDegree = 0 := by
      rw [degree_eq_natDegree (cyclotomic_ne_zero _ _)] at e
      exact_mod_cast e
    rw [natDegree_cyclotomic,Nat.totient_eq_zero] at H
    exact qp H)
  exact ⟨z,isRoot_cyclotomic_iff.mp h⟩
