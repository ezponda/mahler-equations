import ArticleOne.I4Descenso
import Mathlib.NumberTheory.NumberField.ProductFormula
namespace I4Descenso
open NumberField Real
variable {K : Type*} [Field K] [NumberField K]

/-- FinitePlace uses the norm of the prime ideal, so the finite log
bounds must already include the local degree. No omitted place may
contribute more than one. -/
theorem allPlaces (I : K) (S : Finset (FinitePlace K))
    (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ)
    (arch : ∀ v : InfinitePlace K, v I ≤ exp (a v))
    (inside : ∀ v ∈ S, v I ≤ exp (b v))
    (outside : ∀ v : FinitePlace K, v ∉ S → v I ≤ 1) (ne : I ≠ 0) :
    0 ≤ (∑ v, (v.mult : ℝ)*a v) + ∑ v ∈ S, b v := by
  classical
  have supp := FinitePlace.hasFiniteMulSupport ne
  let U := S ∪ supp.toFinset
  have sub : S ⊆ U := Finset.subset_union_left
  have eq := prod_abs_eq_one ne
  rw [finprod_eq_prod_of_mulSupport_subset (fun v : FinitePlace K => v I)
    (s := U) (by intro v hv; exact Finset.mem_union_right _ (supp.mem_toFinset.mpr hv))] at eq
  have hi : (∏ v : InfinitePlace K, v I ^ v.mult) ≤ exp (∑ v, (v.mult : ℝ)*a v) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg _ _) _) ?_
    intro v _
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (arch v) _
  have hf : (∏ v ∈ U, v I) ≤ exp (∑ v ∈ S, b v) := by
    let g := fun v => if v ∈ S then b v else 0
    have same : ∑ v ∈ S, b v = ∑ v ∈ U, g v := by
      calc
        _ = ∑ v ∈ S, g v := Finset.sum_congr rfl fun v hv => by simp [g,hv]
        _ = _ := Finset.sum_subset sub fun v _ hv => by simp [g,hv]
    rw [same, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun v _ => apply_nonneg _ _) ?_
    intro v _
    by_cases h : v ∈ S
    · simpa [g,h] using inside v h
    · simpa [g,h] using outside v h
  apply Real.exp_le_exp.mp
  rw [Real.exp_zero, Real.exp_add, ← eq]
  exact mul_le_mul hi hf (Finset.prod_nonneg fun _ _ => apply_nonneg _ _) (exp_pos _).le

theorem killPrefix (I : K) (S : Finset (FinitePlace K))
    (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ)
    (arch : ∀ v : InfinitePlace K, v I ≤ exp (a v))
    (inside : ∀ v ∈ S, v I ≤ exp (b v))
    (outside : ∀ v : FinitePlace K, v ∉ S → v I ≤ 1)
    (w : ℕ) (C Λ r : ℝ) (pos : 0 < r) (hw : 3 ≤ w) (cost : 6*C*Λ ≤ r*w)
    (total : (∑ v, (v.mult : ℝ)*a v) + ∑ v ∈ S, b v ≤ C*Λ - (↑(w/2) : ℝ)*r) :
    I = 0 :=
  prefixZero I w C Λ r pos hw cost fun ne =>
    (allPlaces I S a b arch inside outside ne).trans total

/-- z n is the cleared coefficient M z_n. -/
noncomputable def commonPrefix (β : K) (z : ℕ → ℤ) (x w : ℕ) : K :=
  ∑ n ∈ Finset.range (x-w), (z n : K) * β^(x-w/2-n)

theorem outsidePrefix (β : K) (z : ℕ → ℤ) (x w : ℕ)
    (v : FinitePlace K) (hv : v β ≤ 1) : v (commonPrefix β z x w) ≤ 1 := by
  have na : IsNonarchimedean v := fun a b => map_add_le_max v a b
  unfold commonPrefix
  induction Finset.range (x-w) using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    apply (map_add_le_max v _ _).trans
    refine max_le ?_ ih
    rw [map_mul,map_pow]
    have iz := na.apply_intCast_le_one (by simp) (map_one v) (fun a => by simp) (n := z n)
    exact (mul_le_of_le_one_left (pow_nonneg (apply_nonneg _ _) _) iz).trans
      (pow_le_one₀ (apply_nonneg _ _) hv)

theorem commonZero (β : K) (z : ℕ → ℤ) (x w : ℕ) (S : Finset (FinitePlace K))
    (cover : ∀ v : FinitePlace K, 1 < v β → v ∈ S)
    (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ)
    (arch : ∀ v : InfinitePlace K, v (commonPrefix β z x w) ≤ exp (a v))
    (inside : ∀ v ∈ S, v (commonPrefix β z x w) ≤ exp (b v))
    (C Λ r : ℝ) (pos : 0 < r) (hw : 3 ≤ w) (cost : 6*C*Λ ≤ r*w)
    (total : (∑ v, (v.mult : ℝ)*a v) + ∑ v ∈ S, b v ≤ C*Λ - (↑(w/2) : ℝ)*r) :
    commonPrefix β z x w = 0 :=
  killPrefix _ S a b arch inside (fun v hv => outsidePrefix β z x w v
    (le_of_not_gt fun h => hv (cover v h))) w C Λ r pos hw cost total
end I4Descenso
