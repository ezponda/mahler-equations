import Core.ThreeSeries174
import Mathlib.RingTheory.Valuation.Basic
noncomputable section
namespace II174.Laurent
open II106 II150 II155 PowerSeries
variable {C : Type} [Field C] {q : ℕ} (w : Setup C q) (m : ℕ) (hm : 0 < m)
/-- Laurent-series embedding, using fractions of power series in X = x^m. -/
def represented (f : O C) : Prop :=
  ∃ A B : PowerSeries C, B ≠ 0 ∧ w.world.inc f =
    w.world.ps (expand m hm.ne' A) / w.world.ps (expand m hm.ne' B)

private theorem clear (f : O C) (series : represented w m hm f) :
    ∃ (r : RatFunc C) (F : PowerSeries C), r ≠ 0 ∧
      w.world.inc (rho w m hm r * f) = w.world.ps (expand m hm.ne' F) := by
  obtain ⟨A,B,hB,e⟩ := series
  let n := B.order.toNat
  obtain ⟨U,hU⟩ := X_pow_order_dvd (φ:=B)
  have hz : constantCoeff U ≠ 0 := by
    have H := coeff_order hB
    change coeff n B ≠ 0 at H
    rw [hU] at H
    simpa [n,coeff_X_pow_mul',coeff_zero_eq_constantCoeff] using H
  let ψ := w.world.ps.comp (expand m hm.ne').toRingHom
  have hn : ψ X ^ n ≠ 0 := by
    have nx : ψ X ≠ 0 := by
      change w.world.ps (expand m hm.ne' X) ≠ 0
      rw [map_ne_zero_iff _ w.world.inj,expand_X]
      exact pow_ne_zero _ X_ne_zero
    exact pow_ne_zero _ nx
  have inv : ψ U * ψ U⁻¹ = 1 := by rw [← map_mul,PowerSeries.mul_inv_cancel _ hz,map_one]
  refine ⟨RatFunc.X^n,A * U⁻¹,pow_ne_zero _ RatFunc.X_ne_zero,?_⟩
  have hx : w.world.inc (rho w m hm RatFunc.X) = ψ X := by
    rw [rho_X,map_pow,← w.world.atX]
    simp [ψ,expand_X]
  change w.world.inc f = ψ A / ψ B at e
  change _ = ψ _
  rw [map_mul,map_pow,map_pow,hx,e,map_mul,hU,map_mul,map_pow]
  change ψ X ^ n * (ψ A / (ψ X ^ n * ψ U)) = _
  rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ hn,div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right inv]

theorem descent (st : StableTwo w m hm) (f : O C)
    (stable : letI := (rho w m hm).toAlgebra
       f ∈ IntermediateField.adjoin (RatFunc C) ({w.σ f} : Set (O C)))
    (series : represented w m hm f) : ∃ z, rho w m hm z = f := by
  obtain ⟨r,F,hr,e⟩ := clear w m hm f series
  let := (rho w m hm).toAlgebra
  let a := rho w m hm r
  have ha : a ≠ 0 := (map_ne_zero_iff _ (rho w m hm).injective).mpr hr
  let D := IntermediateField.adjoin (RatFunc C) ({w.σ (a*f)} : Set (O C))
  have hs : w.σ f ∈ D := by
    have h : w.σ (a*f) ∈ D := IntermediateField.mem_adjoin_simple_self _ _
    rw [map_mul] at h
    have hσ : w.σ a ∈ D := by
      unfold a
      rw [rho_sig]
      exact D.algebraMap_mem _
    simpa only [mul_div_cancel_left₀ _ ((map_ne_zero_iff _ w.σ.injective).mpr ha)] using D.div_mem h hσ
  have hf : f ∈ D := IntermediateField.adjoin_simple_le_iff.mpr hs stable
  have hae : a * f ∈ D := D.mul_mem (D.algebraMap_mem r) hf
  obtain ⟨z,hz⟩ := seriesDescent w m hm st _ hae ⟨F,e⟩
  refine ⟨z/r,?_⟩
  rw [map_div₀,hz,mul_div_cancel_left₀ _ ha]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (O C) Γ)
    (hc : ∀ c : C, c ≠ 0 → v (w.world.c c) = 1) (hx : v (w.world.x^m) < 1)

include hc hx in
private theorem bound (P : Polynomial C) :
    v (P.eval₂ w.world.c (w.world.x^m)) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    rw [Polynomial.eval₂_add]
    exact (v.map_add _ _).trans (max_le a b)
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_pow,Polynomial.eval₂_X,map_mul,map_pow]
    by_cases h : c = 0
    · simp [h]
    rw [hc _ h,one_mul]
    exact pow_le_one₀ zero_le hx.le

include hc hx in
theorem positive (z : RatFunc C) (h : v (rho w m hm z) < 1) :
    z.num.eval 0 = 0 ∧ z.denom.eval 0 ≠ 0 := by
  have E : z * II106.rf z.denom = II106.rf z.num :=
    (eq_div_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr z.denom_ne_zero)).mp
      (RatFunc.num_div_denom z).symm
  have n : v (z.num.eval₂ w.world.c (w.world.x^m)) < 1 := by
    rw [← rho_rf w m hm,← E,map_mul,map_mul,rho_rf]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (bound w m v hc hx _)) h
  have hn : z.num.eval 0 = 0 := by
    by_contra hn
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hn
    have d : v (z.num.divX.eval₂ w.world.c (w.world.x^m) * w.world.x^m) < v (w.world.c (z.num.coeff 0)) := by
      rw [map_mul,hc _ hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (bound w m v hc hx _)) hx
    rw [← Polynomial.divX_mul_X_add z.num,Polynomial.eval₂_add,Polynomial.eval₂_mul,
      Polynomial.eval₂_X,Polynomial.eval₂_C,add_comm,v.map_add_eq_of_lt_left d,hc _ hn] at n
    exact (lt_irrefl _ n)
  refine ⟨hn,?_⟩
  intro hd
  obtain ⟨P,Q,H⟩ := z.isCoprime_num_denom
  have e := congrArg (Polynomial.eval (0:C)) H
  simp [hn,hd] at e

end II174.Laurent
