import Core.Return151
noncomputable section
namespace II153
open II150 II151 MvPolynomial

def boxPoly (l b c : ℕ) : CostPoly :=
  C (b : ℝ) * X 0 * (X 1 * C ((Real.log l)⁻¹) + 1)^c + 1

theorem boxBound (l : ℕ) [hp : Fact l.Prime] (b c : ℕ) {m D M : ℕ} (ns : Fin m → ℕ)
    (h : 0 < M) :
    ((b * (Finset.univ.image ns).card * (Nat.log l M + 1)^c + 1 : ℕ) : ℝ) ≤
      cost (boxPoly l b c) ns D M := by
  have pos : (1:ℝ) < l := by exact_mod_cast hp.out.one_lt
  have e : (Nat.log l M : ℝ) ≤ Real.log M * (Real.log l)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (Real.log_pos pos),← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith : (0:ℝ) < l) _)
      (by exact_mod_cast Nat.pow_log_le_self l h.ne')
  have E : cost (boxPoly l b c) ns D M =
      (b : ℝ) * (Finset.univ.image ns).card * (Real.log M * (Real.log l)⁻¹ + 1)^c + 1 := by
    simp [cost,boxPoly]
  rw [E]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add e le_rfl) c) (by positivity)) le_rfl

theorem boxPrice (l : ℕ) [Fact l.Prime] (b c : ℕ) :
    ∃ B : CostPoly, ∀ {m D M : ℕ} (ns : Fin m → ℕ), 0 < M →
      ((b * (Finset.univ.image ns).card * (Nat.log l M + 1)^c + 1 : ℕ) : ℝ) ≤ cost B ns D M :=
  ⟨boxPoly l b c,fun {_ _ _} ns h => boxBound l b c ns h⟩
