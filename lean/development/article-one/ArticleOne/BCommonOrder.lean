import ArticleOne.BCommon
import ArticleOne.BOrderIdeal
noncomputable section
namespace I6B.Elim
open ArticleI
variable {a h d b D M : ℕ} {S : Alphabet}

theorem apply_series (p : Common a) (v : Fin a → PowerSeries K) :
    applyCommon PowerSeries.X v p = MvPolynomial.eval v (MvPolynomial.map includeZ p) := by
  rw [MvPolynomial.eval_map]
  have E : (Polynomial.aeval (R := K) (PowerSeries.X : PowerSeries K)).toRingHom = includeZ := by
    apply RingHom.ext
    intro q
    change Polynomial.aeval PowerSeries.X q = (q : PowerSeries K)
    rw [Polynomial.aeval_def]
    exact Polynomial.eval₂_C_X_eq_coe
  change MvPolynomial.eval₂Hom _ v p = _
  rw [E]
  rfl

theorem single_common (hs : Bases S) (g : S) (one : ∀ i : S, i = g) (hm : 0 < M)
    (w : Fin a → Weight S M b D) (hi : Independent fun i => (w i).seq)
    (p : Common a) (nz : p ≠ 0) (good : Good h d p) :
    1 + (applyCommon PowerSeries.X (series w) p).order ≤
    (↑((h+1) * cost g.val b D (M * prodBase S ^ Nat.log 2 M) d ^ d) : ℕ∞) := by
  rw [apply_series]
  exact single_order hs g one hm w hi p nz good.2 good.1
end I6B.Elim
