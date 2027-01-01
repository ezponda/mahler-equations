import Exact.Decimation

/-! The cyclic mean is the projection onto indices divisible by the order. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
variable {p : ℕ}

theorem meanFormula (hp : p.Prime) (n : ℕ) (f : Series) :
    ∃ g : Rot p, (∑ j ∈ range (p^n), rotate (g^j) f) =
      ((p^n : ℕ) : K) • V (p^n) (down (p^n) f) := by
  let d := p^n
  have hd : 0 < d := pow_pos hp.pos n
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨w,hw⟩ := (enoughK d).prim
  let v := Units.mk0 w (hw.ne_zero hd.ne')
  let g : Rot p := ⟨v,n,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hw.pow_eq_one)⟩
  refine ⟨g,?_⟩
  apply PowerSeries.ext
  intro i
  have e (j : ℕ) : coeff i (rotate (g^j) f) = (w^i)^j * coeff i f := by
    change coeff i (rescale (rootVal p (g^j)) f) = _
    rw [coeff_rescale,map_pow,← pow_mul,mul_comm j,pow_mul]
    rfl
  rw [map_sum,map_smul,V,coeff_mk,downCoeff]
  simp only [e,← sum_mul,smul_eq_mul]
  by_cases div : d ∣ i
  · have one : w^i = 1 := (hw.pow_eq_one_iff_dvd i).mpr div
    rw [if_pos div,Nat.mul_div_cancel' div]
    simp [one]
  · have ne : w^i ≠ 1 := mt (hw.pow_eq_one_iff_dvd i).mp div
    rw [if_neg div,geom_sum_eq ne,← pow_mul,mul_comm i,pow_mul,hw.pow_eq_one]
    simp

theorem fixedResidual (hp : p.Prime) {f : Series} (fix : f ∈ fixedMod p) (n : ℕ) :
    f - V (p^n) (down (p^n) f) ∈ rational := by
  obtain ⟨g,e⟩ := meanFormula hp n f
  have mem := rational.sum_mem (t:=range (p^n)) fun j _ => fix (g^j)
  rw [sum_sub_distrib,e,sum_const,card_range,← Nat.cast_smul_eq_nsmul K,← smul_sub] at mem
  have nz : ((p^n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'
  simpa only [inv_smul_smul₀ nz,neg_sub] using rational.neg_mem (rational.smul_mem
    (((p^n : ℕ) : K)⁻¹) mem)
end ArticleI
