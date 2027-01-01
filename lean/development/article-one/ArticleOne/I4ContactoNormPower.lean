import ArticleOne.I4ContactoCanonical
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Field.Ultra
open ArticleI Real
namespace I4Contacto
noncomputable section

variable {F : Type*} [NormedField F]

def normPower (t : ℝ) (pt : 0 < t) (ultra : IsNonarchimedean (norm : F → ℝ)) :
    AbsoluteValue F ℝ where
  toFun x := ‖x‖^t
  map_mul' x y := by rw [norm_mul,mul_rpow (norm_nonneg _) (norm_nonneg _)]
  nonneg' x := rpow_nonneg (norm_nonneg _) _
  eq_zero' x := by rw [rpow_eq_zero (norm_nonneg _) pt.ne',norm_eq_zero]
  add_le' x y := by
    refine (rpow_le_rpow (norm_nonneg _) (ultra x y) pt.le).trans ?_
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (rpow_nonneg (norm_nonneg _) _)

theorem normPowerDist (t : ℝ) (pt : 0 < t) (ultra : IsNonarchimedean (norm : F → ℝ))
    (x y : WithAbs (normPower t pt ultra)) :
    dist x y = dist (WithAbs.equiv _ x) (WithAbs.equiv _ y)^t := by
  rw [dist_eq_norm,dist_eq_norm,WithAbs.norm_eq_apply_ofAbs]
  rfl

def normPowerUniformEquiv (t : ℝ) (pt : 0 < t) (ultra : IsNonarchimedean (norm : F → ℝ)) :
    WithAbs (normPower t pt ultra) ≃ᵤ F where
  toEquiv := (WithAbs.equiv _).toEquiv
  uniformContinuous_toFun := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε pε
    refine ⟨ε^t,rpow_pos_of_pos pε _,?_⟩
    intro x y h
    change dist (WithAbs.equiv _ x) (WithAbs.equiv _ y) < ε
    exact (rpow_lt_rpow_iff dist_nonneg pε.le pt).mp ((normPowerDist t pt ultra x y).symm.trans_lt h)
  uniformContinuous_invFun := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε pε
    refine ⟨ε^t⁻¹,rpow_pos_of_pos pε _,?_⟩
    intro x y h
    change dist ((WithAbs.equiv _).symm x) ((WithAbs.equiv _).symm y) < ε
    rw [normPowerDist]
    simpa only [RingEquiv.apply_symm_apply,rpow_inv_rpow pε.le pt.ne'] using
      rpow_lt_rpow dist_nonneg h pt

theorem normPowerComplete [CompleteSpace F] (t : ℝ) (pt : 0 < t)
    (ultra : IsNonarchimedean (norm : F → ℝ)) : CompleteSpace (WithAbs (normPower t pt ultra)) :=
  (normPowerUniformEquiv t pt ultra).completeSpace_iff.mpr inferInstance

theorem norm_le_one_of_integral {E : Type*} [NormedField E] (φ : K →+* E)
    (ultra : IsNonarchimedean (norm : E → ℝ)) (a : K) (ia : IsIntegral ℤ a) : ‖φ a‖ ≤ 1 := by
  obtain ⟨p,monic,hp⟩ := ia.map φ.toIntAlgHom
  rw [Polynomial.eval₂_eq_sum_range] at hp
  by_contra! h
  let g (i : ℕ) := algebraMap ℤ E (p.coeff i) * (φ a)^i
  have large : ‖g p.natDegree‖ = ‖φ a‖^p.natDegree := by
    simp [g,Polynomial.coeff_natDegree,monic.leadingCoeff,norm_pow]
  have lt (i) (hi : i ∈ Finset.range (p.natDegree+1)) (ne : i ≠ p.natDegree) :
      ‖g i‖ < ‖g p.natDegree‖ := by
    rw [large]
    change ‖algebraMap ℤ E (p.coeff i) * (φ a)^i‖ < _
    rw [norm_mul,norm_pow,show algebraMap ℤ E (p.coeff i) = (p.coeff i:E) by simp]
    have hi' : i < p.natDegree := by
      have hh := Finset.mem_range.mp hi
      omega
    have c := ultra.apply_intCast_le_one (by simp) norm_one norm_neg (n:=p.coeff i)
    exact (mul_le_of_le_one_left (by positivity) c).trans_lt (pow_lt_pow_right₀ h hi')
  have e := ultra.apply_sum_eq_of_lt (f_neg:=norm_neg)
    (s:=Finset.range (p.natDegree+1)) (g:=g) (Finset.mem_range.mpr (Nat.lt_succ_self _)) lt
  change (∑ i ∈ Finset.range (p.natDegree+1), g i) = 0 at hp
  rw [hp,norm_zero,large] at e
  exact (pow_pos (zero_lt_one.trans h) _).ne' e.symm
