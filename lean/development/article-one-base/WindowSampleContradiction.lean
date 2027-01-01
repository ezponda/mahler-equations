import WindowCoordinate
import GridEndpoint

/-! Turn recovery of one fixed nonzero coordinate into the normalized
finite family required by integer clearing. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y : Type} [Fintype Y] {g : X ⊕ Y → Series} {z : X ⊕ Y → ℂ}
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ}

/-- The fixed normalization is paid once, after the tensor has been
identified. It is independent of every individual sample. -/
theorem normalizeFixedRayRecovery (m₀ : P₀.support)
    (ai : AlgebraicIndependent ℚ (z ∘ Sum.inr)) (k : ℕ)
    (scale : ∀ N : ℕ, ∃ w ≥ N, ∃ (I : Type) (_ : Fintype I)
      (a : I → Sample g z P₀ k w) (c : I → ℂ),
        (∑ i, ‖c i‖) ≤ (w:ℝ)^k ∧
        ∑ i, c i*(a i).value = MvPolynomial.aeval (z ∘ Sum.inr) (rayCoordinate P₀ m₀)) :
    ∀ N : ℕ, ∃ w ≥ N, ∃ (I : Type) (_ : Fintype I)
      (a : I → Sample g z P₀ (k+1) w) (c : I → ℂ),
        (∑ i, ‖c i‖) ≤ (w:ℝ)^(k+1) ∧ 1 ≤ ‖∑ i, c i*(a i).value‖ := by
  let R := MvPolynomial.aeval (z ∘ Sum.inr) (rayCoordinate P₀ m₀)
  have nz : R ≠ 0 := rayCoordinate_ne_zero z ai
  let t := R⁻¹
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ‖t‖
  intro N
  obtain ⟨w,hw,I,inst,a,c,cost,value⟩ := scale (N+N₀+2)
  have w1 : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  refine ⟨w,by omega,I,inst,fun i => Grid.raise (a i) w1 (Nat.le_succ k),fun i => t*c i,?_,?_⟩
  · simp only [norm_mul,← mul_sum]
    rw [pow_succ']
    exact mul_le_mul (hN₀.le.trans (by exact_mod_cast (show N₀ ≤ w by omega)))
      cost (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · change 1 ≤ ‖∑ i, t*c i*(a i).value‖
    simp only [mul_assoc,← mul_sum,value]
    change 1 ≤ ‖R⁻¹*R‖
    simp [nz]

end ArticleI.Manuscript.WindowRawArrays
