import Exact.Rational

noncomputable section
namespace ArticleI
open Polynomial

theorem normUnity {z : ℂ} {m : ℕ} (hm : 0 < m) (h : z^m = 1) : ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
  rw [← norm_pow,h,norm_one,one_pow]

theorem convMul {f g : Series} (hf : Converges f) (hg : Converges g) : Converges (f*g) := by
  intro z hz
  rw [productTerms]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm (hf z hz) (hg z hz)

theorem convPoly (N : K[X]) : Converges (N : Series) := by
  intro z _
  apply summable_of_ne_finset_zero (s := N.support)
  intro n hn
  simp [term,Polynomial.coeff_coe,notMem_support_iff.mp hn]

def geometricInverse (w : K) : Series := PowerSeries.mk fun n => -w⁻¹ * (w⁻¹)^n

theorem geometricIdentity {w : K} (hw : w ≠ 0) :
    (((X - C w : K[X]) : Series) * geometricInverse w) = 1 := by
  rw [coe_sub,coe_X,coe_C,sub_mul,mul_comm PowerSeries.X,← pow_one PowerSeries.X]
  apply PowerSeries.ext
  intro n
  rw [map_sub,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_C_mul,PowerSeries.coeff_one]
  cases n with
  | zero => simp [geometricInverse,hw]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,if_pos (show 1 ≤ n+1 by omega),
      geometricInverse,PowerSeries.coeff_mk,pow_succ]
    field_simp
    ring

theorem geometricConverges {w : K} (hw : ‖embed w‖ = 1) :
    Converges (geometricInverse w) := by
  intro z hz
  simpa only [term,geometricInverse,PowerSeries.coeff_mk,map_mul,map_neg,map_inv₀,map_pow,
    norm_mul,norm_pow,norm_neg,norm_inv,hw,inv_one,one_pow,one_mul] using
    summable_geometric_of_lt_one (norm_nonneg _) hz

theorem inverseConverges (D : K[X]) (h0 : D.eval 0 ≠ 0) (h : Cyclotomic D) :
    ∃ B : Series, (D : Series) * B = 1 ∧ Converges B := by
  let : IsAlgClosed K := (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  by_cases hc : D.degree = 0
  · have eq := eq_C_of_degree_eq_zero hc
    let a := D.coeff 0
    have ha : a ≠ 0 := by rw [← coeff_zero_eq_eval_zero] at h0; exact h0
    refine ⟨(C a⁻¹ : K[X]),?_,convPoly _⟩
    conv_lhs => lhs; rw [eq]
    rw [← coe_mul,← map_mul]
    simp [a,show D.coeff 0 ≠ 0 from ha]
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root D hc
  obtain ⟨E,hE⟩ := dvd_iff_isRoot.mpr hw
  change D.eval w = 0 at hw
  have hn := h0
  rw [hE,eval_mul] at hn
  have he := right_ne_zero_of_mul hn
  have nz : E ≠ 0 := by intro e; simp [e] at he
  have hcycl : Cyclotomic E := by
    intro z hz
    apply h z
    rw [hE,eval₂_mul,hz,mul_zero]
  have lt : E.natDegree < D.natDegree := by
    rw [hE,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C]
    omega
  obtain ⟨B,hB,cv⟩ := inverseConverges E he hcycl
  obtain ⟨m,hm,pow⟩ := h (embed w) (by rw [eval₂_at_apply,hw,map_zero])
  have nw : w ≠ 0 := by intro e; subst w; exact h0 hw
  refine ⟨geometricInverse w * B,?_,convMul (geometricConverges (normUnity hm pow)) cv⟩
  rw [hE,coe_mul,mul_mul_mul_comm,geometricIdentity nw,hB,one_mul]
termination_by D.natDegree

theorem rhsConverges {R : Series} (h : AllowedRHS R) : Converges R := by
  obtain ⟨_,N,D,⟨h0,hD⟩,h⟩ := h
  obtain ⟨B,hB,cv⟩ := inverseConverges D h0 h
  have eq : R = (N : Series) * B := by
    rw [← hD,mul_comm (D : Series),mul_assoc,hB,mul_one]
  rw [eq]
  exact convMul (convPoly _) cv
end ArticleI
