import ArticleOne.BOrderIdeal
import ArticleOne.BSimultaneous
noncomputable section
namespace I6B.Elim
open ArticleI PowerSeries
variable {a k r d h : ℕ}

theorem split_order (P : Blocks a r k) (hr : 0 < r) (hk : k = 2*(a+r))
    (deg : degrees P h d) (base : Fin k)
    (y : Fin a → PowerSeries K) (x : Fin k → Fin r → PowerSeries K)
    (w : ℕ∞) (le : ∀ i, w ≤ (equation PowerSeries.X y (x i) (P i)).order) :
    ∃ (D : Common a) (B : Common (L r k)), D ≠ 0 ∧ B ≠ 0 ∧
      Good (k*ell r k d*h) (k*ell r k d*d) D ∧ Good (k*ell r k d*h) (ell r k d) B ∧
      w ≤ (applyCommon PowerSeries.X y D).order +
        (applyCommon PowerSeries.X (diff base x) B).order := by
  obtain ⟨D,B,p,q,u,v,H⟩ := simultaneous P hr hk deg base PowerSeries.X y x
  exact ⟨D,B,p,q,u,v,by rw [← order_mul]; exact order_ideal _ w le H⟩
end I6B.Elim
