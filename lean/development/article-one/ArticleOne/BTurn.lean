import ArticleOne.BPack
import ArticleOne.BSplitOrder
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {a r h d T : ℕ}

abbrev Table (a r : ℕ) := MvPolynomial (Fin r) (Poly (Fin a))
def TableBound (h d : ℕ) (P : Table a r) :=
  P.totalDegree ≤ d ∧ ∀ s ∈ P.support, Short h (P.coeff s) ∧ (P.coeff s).totalDegree ≤ d

def tableEval (P : Table a r) (y : Fin a → PowerSeries K) (x : Fin r → PowerSeries K) :=
  eval₂Hom (eval y) x P

def turnTable (h d T : ℕ) (z : K) (u : Fin a → PowerSeries K) (P : Table a r) :=
  ∑ s ∈ P.support, monomial s (turn h d T z u (P.coeff s))

theorem turnTable_spec {z : K} (nz : z ≠ 0) (u y : Fin a → PowerSeries K)
    (ht : 0 < T) (L : ∀ i, Low T (u i * (1-PowerSeries.X^T)))
    (E : ∀ i, u i + y i = PowerSeries.rescale z (y i))
    {P : Table a r} (l : TableBound h d P) (x : Fin r → PowerSeries K) :
    let Q := turnTable h d T z u P
    Q.support = P.support ∧ Q.totalDegree = P.totalDegree ∧
    (∀ s ∈ Q.support, Good (h+d*T) d (Q.coeff s)) ∧
    (equation PowerSeries.X y (fun i => PowerSeries.rescale z (x i)) Q).order =
      (tableEval P y x).order := by
  let Q := turnTable h d T z u P
  have coeff (s) : Q.coeff s =
      if s ∈ P.support then turn h d T z u (P.coeff s) else 0 := by
    unfold Q turnTable
    rw [coeff_sum]
    simp only [coeff_monomial,Finset.sum_ite_eq']
  have aux (s) (p : s ∈ P.support) :=
    turn_spec nz u y y ht L E (l.2 s p).1 (l.2 s p).2
  have supp : Q.support = P.support := by
    ext s
    rw [mem_support_iff,coeff]
    by_cases p : s ∈ P.support
    · rw [ite_eq_left p]
      exact iff_of_true ((aux s p).2.1 (mem_support_iff.mp p)) p
    simp [p]
  refine ⟨supp,by change Q.totalDegree = _; unfold totalDegree; rw [supp],?_,?_⟩
  · intro s hs
    have H := supp ▸ (show s ∈ Q.support from hs)
    change Good _ _ (Q.coeff s)
    rw [coeff,ite_eq_left H]
    exact (aux s H).1
  have F : equation PowerSeries.X y (fun i => PowerSeries.rescale z (x i)) Q =
      (1-PowerSeries.X^T)^d * PowerSeries.rescale z (tableEval P y x) := by
    have G := congrArg (eval₂Hom (eval y) x) P.as_sum
    rw [map_sum] at G
    unfold Q turnTable equation tableEval
    rw [map_sum,G,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [eval₂Hom_monomial,eval₂Hom_monomial]
    change applyCommon PowerSeries.X y (turn h d T z u (P.coeff s)) * _ = _
    rw [(aux s hs).2.2,map_mul,mul_assoc]
    unfold Finsupp.prod
    simp only [map_prod,map_pow]
  change (equation PowerSeries.X y (fun i => PowerSeries.rescale z (x i)) Q).order = _
  rw [F,order_clear _ ht,order_rotate _ nz]
end I6B.Elim
