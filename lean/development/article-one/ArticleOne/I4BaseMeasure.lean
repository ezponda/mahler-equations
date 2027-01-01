import ArticleOne.I4BaseNoRelation
import ArticleOne.I4BaseTune
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter MvPolynomial
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] [Nonempty J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {τ : K →+* ℂ} {α : K}

/-- Quantitative conclusion at the specified embedding. The log height
may be any simultaneous upper bound for the integral coefficients. -/
theorem measure (w : Model B) (hs : PrimeSet S) (logs : LogInput S)
    (ind : IndependentClasses B) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → K) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ u : ℕ, ∀ᶠ h : ℝ in atTop,
      ∀ F : MvPolynomial J K, F ≠ 0 → F.totalDegree ≤ u →
      (∀ i ∈ F.support, IntegralHouse (F.coeff i) h) →
      -(C*h*exp (C*(log h)^(1-η))) ≤ log ‖eval₂Hom τ (xi B τ α β) F‖ := by
  obtain ⟨δ,A,c,p,s,dp,ap,cp,b⟩ := scaleFree w hs logs ind nz disc β
  obtain ⟨C,η,l,r,t⟩ := tune s dp ap cp
  refine ⟨C,η,l,r,fun u => ?_⟩
  filter_upwards [t,(growH ap).eventually (b u),eventually_ge_atTop (0:ℝ)] with h v g hn F ne deg house
  have le : h ≤ chooseH A h/A := (le_div_iff₀ (zero_lt_one.trans_le ap)).mpr
    (by rw [mul_comm]; exact Nat.le_ceil _)
  have e := g F h ne deg hn le house
  have pos := (exp_pos _).trans_le e
  exact (le_log_iff_exp_le pos).mpr ((exp_le_exp.mpr (neg_le_neg v)).trans e)
end I4Base.First
