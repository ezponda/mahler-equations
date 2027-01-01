import ArticleOne.I4ContactoAngleScoreSampling
open scoped ENNReal
namespace I4Contacto.Angles

/-- Finite union budget for the three estimates in the score argument. -/
theorem scoreBudget {G : ℕ} (pG : 0 < G) :
    ENNReal.ofReal (1/(100*(G:ℝ))) +
      ((2*G:ℕ):ENNReal)*ENNReal.ofReal (5/(256*(G:ℝ)^2)) +
      ENNReal.ofReal (1/(16*(G:ℝ))) < ENNReal.ofReal (9/(80*(G:ℝ))) := by
  have g : 0 < (G:ℝ) := Nat.cast_pos.mpr pG
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  push_cast
  have eq : (2*(G:ℝ))*(5/(256*(G:ℝ)^2)) = (5/128)/(G:ℝ) := by
    field_simp [g.ne']
    <;> ring
  rw [eq]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  apply (mul_lt_mul_iff_right₀ g).mp
  field_simp [g.ne']
  nlinarith only [g]
