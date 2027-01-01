import ArticleOne.BCommonOrder
import ArticleOne.BTransform
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {a h d T : ℕ}

def pack (h : ℕ) (p : Poly (Fin a)) : Common a :=
  ∑ s ∈ p.support, monomial s (PowerSeries.trunc (h+1) (p.coeff s))

theorem pack_coeff (p : Poly (Fin a)) (s : Fin a →₀ ℕ) :
    (pack h p).coeff s = PowerSeries.trunc (h+1) (p.coeff s) := by
  rw [pack,coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,map_zero]

theorem unpack {p : Poly (Fin a)} (l : Short h p) :
    MvPolynomial.map includeZ (pack h p) = p := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_map,pack_coeff]
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n ((PowerSeries.trunc (h+1) (p.coeff s) : Polynomial K) :
    PowerSeries K) = _
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  · exact (l s n (by omega)).symm

theorem packed_good {p : Poly (Fin a)} (h : ℕ) (deg : p.totalDegree ≤ d) :
    Good h d (pack h p) := by
  constructor
  · apply totalDegree_finsetSum_le
    intro s hs
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hs).trans deg)
  intro s
  rw [pack_coeff]
  exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)

def turn (h d T : ℕ) (z : K) (u : Fin a → PowerSeries K) (p : Poly (Fin a)) :=
  pack (h+d*T) (act z u T d p)

theorem turn_spec {z : K} (nz : z ≠ 0) (u x y : Fin a → PowerSeries K)
    (ht : 0 < T) (L : ∀ i, Low T (u i * (1-PowerSeries.X^T)))
    (E : ∀ i, u i + y i = PowerSeries.rescale z (x i))
    {p : Poly (Fin a)} (l : Short h p) (b : p.totalDegree ≤ d) :
    Good (h+d*T) d (turn h d T z u p) ∧
    (p ≠ 0 → turn h d T z u p ≠ 0) ∧
    applyCommon PowerSeries.X y (turn h d T z u p) =
      (1-PowerSeries.X^T)^d * PowerSeries.rescale z (eval x p) := by
  obtain ⟨H,D⟩ := act_bounds z u L l b
  refine ⟨packed_good _ D,?_,?_⟩
  · intro hn bad
    apply act_ne nz u ht d hn
    rw [← unpack H,show pack (h+d*T) (act z u T d p) = 0 from bad,map_zero]
  rw [apply_series,turn,unpack H,act_eval _ _ x _ E]
end I6B.Elim
