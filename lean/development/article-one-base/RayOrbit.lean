import RayCompanion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Normed

/-! Regularity and admissibility of the one-base ray orbit. -/
namespace ArticleI.Manuscript
open Filter Polynomial
open scoped Topology

theorem rayOrbitNonvanishing (q : ℕ) (hq : 2 ≤ q) (α : K) (inside : InDisc α)
    (f : ℂ → ℂ) (analytic : AnalyticAt ℂ f 0)
    (nonzero : ¬ ∀ᶠ z in 𝓝 (0:ℂ), f z = 0) :
    ∀ᶠ n : ℕ in atTop, f ((embed α)^(q^n)) ≠ 0 := by
  have large := tendsto_pow_atTop_atTop_of_one_lt (show 1 < q by omega)
  have lim : Tendsto (fun n : ℕ => (embed α)^(q^n)) atTop (𝓝 (0:ℂ)) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one inside.2).comp large
  have punctured : Tendsto (fun n : ℕ => (embed α)^(q^n)) atTop (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨lim,Eventually.of_forall fun n => ?_⟩
    exact pow_ne_zero _ ((map_ne_zero_iff embed embed.injective).mpr inside.1)
  exact punctured.eventually ((analytic.eventually_eq_zero_or_eventually_ne_zero).resolve_left nonzero)

theorem rayOrbitNoPoles (q : ℕ) (hq : 2 ≤ q) (α : K) (inside : InDisc α)
    (D : Polynomial K) (roots : Cyclotomic D) (n : ℕ) :
    D.eval₂ embed ((embed α)^(q^n)) ≠ 0 := by
  intro zero
  obtain ⟨m,hm,root⟩ := roots _ zero
  have orbit : ‖(embed α)^(q^n)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) inside.2 (pow_ne_zero _ (by omega))
  have small : ‖(embed α)^(q^n)‖^m < 1 :=
    pow_lt_one₀ (norm_nonneg _) orbit hm.ne'
  rw [← norm_pow,root,norm_one] at small
  exact (lt_irrefl _ small)

end ArticleI.Manuscript
