import Mathlib.Analysis.Normed.Ring.Ultra
import Core.Main117
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.Padics.PadicNumbers
namespace II180
open NumberField Real Finset Polynomial
open scoped NumberField Classical

theorem natLower (V : Type) [NormedField V] {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] V]
    (n : ℕ) (hn : 0 < n) : 1 ≤ (n:ℝ)*‖(n:V)‖ := by
  have hp0 : 0 < p := hp.out.pos
  rw [← map_natCast (algebraMap ℚ_[p] V),norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),Padic.valuation_natCast,
    zpow_neg,zpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd)

variable {E V : Type} [Field E] [NormedField V] [IsUltrametricDist V]
theorem integralBound (σ : E →+* V) (x:E) (h : IsIntegral ℤ x) : ‖σ x‖ ≤ 1 := by
  obtain ⟨P,hP,hz⟩ := (show IsIntegral ℤ (σ x) from h.map σ.toIntAlgHom)
  rw [eval₂_eq_sum_range,sum_range_succ,← leadingCoeff,hP.leadingCoeff,
    map_one,one_mul] at hz
  by_contra! hbig
  have lt (i : ℕ) (hi : i ≤ P.natDegree) :
      ‖∑ j ∈ range i, algebraMap ℤ V (P.coeff j) * σ x ^ j‖ < ‖σ x‖^P.natDegree := by
    induction i with
    | zero => simp only [range_zero,sum_empty,norm_zero]; exact pow_pos (by linarith) _
    | succ i ih =>
      rw [sum_range_succ]
      apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      refine max_lt (ih (by omega)) ?_
      rw [norm_mul,norm_pow,algebraMap_int_eq]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
        (IsUltrametricDist.norm_intCast_le_one _ _)) (pow_lt_pow_right₀ hbig hi)
  have e := lt _ le_rfl
  rw [eq_neg_of_add_eq_zero_left hz,norm_neg,norm_pow] at e
  exact lt_irrefl _ e

variable [NumberField E] {p : ℕ} [hp : Fact p.Prime] [na : NormedAlgebra ℚ_[p] V]

include hp na in
theorem leading (σ : E →+* V) (c : E) (hc : c ≠ 0) (a : ℕ) (ha : 0 < a)
    (hi : IsIntegral ℤ ((a:E)*c)) (D B : ℝ) (hd : (a:ℝ) ≤ exp D)
    (hb : ∀ τ : E →+* ℂ, ‖τ c‖ ≤ exp B) :
    exp (-((Module.finrank ℚ E:ℝ)*(D+B))) ≤ ‖σ c‖ := by
  let z : 𝓞 E := ⟨(a:E)*c,hi⟩
  have hz : z ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp
    (mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hc)
  let n := (Algebra.norm ℤ z).natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R:=ℤ)).mpr hz)
  have hnle : (n:ℝ) ≤ exp ((Module.finrank ℚ E:ℝ)*(D+B)) := by
    obtain ⟨τ,_⟩ := exists_conjugate_one_le_norm hz
    have h : (n:ℝ) = ‖Algebra.norm ℚ (z:E)‖ := by
      rw [← Algebra.coe_norm_int,← Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast]
      simp [n]
    have hh : house c ≤ exp B := (pi_norm_le_iff_of_nonneg (exp_pos B).le).mpr fun τ => hb τ
    have he : house (z:E) ≤ exp (D+B) := by
      change house ((a:E)*c) ≤ _
      rw [house_nat_mul,exp_add]
      exact mul_le_mul hd hh (house_nonneg _) (exp_pos _).le
    rw [h,exp_nat_mul]
    refine (norm_norm_le_norm_mul_house_pow _ τ).trans ?_
    calc
      _ ≤ exp (D+B) * exp (D+B) ^ (Module.finrank ℚ E - 1) := by
        have hτ := (norm_embedding_le_house (z:E) τ).trans he
        have := house_nonneg (z:E)
        gcongr
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel Module.finrank_pos]

  have dv := Ideal.absNorm_mem (Ideal.span ({z} : Set (𝓞 E)))
  rw [Ideal.absNorm_span_singleton,Ideal.mem_span_singleton] at dv
  obtain ⟨w,hw⟩ := dv
  have eq : (n:E) = (z:E)*(w:E) := by
    simpa [n] using congrArg (algebraMap (𝓞 E) E) hw
  have hnv : ‖(n:V)‖ ≤ ‖σ c‖ := by
    rw [← map_natCast σ,eq,map_mul,norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (integralBound σ _ w.property))
    change ‖σ ((a:E)*c)‖ ≤ _
    rw [map_mul,map_natCast,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm]
  exact (natLower V (p:=p) n hn).trans (mul_le_mul hnle hnv (norm_nonneg _) (exp_pos _).le)

end II180
