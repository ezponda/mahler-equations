import Exact.WindowCount
import Exact.ReciprocalWindows

/-! The conductor drop survives coefficient extraction. Inverting the
full Cartesian family then gives one original sample with a lower bound. -/
noncomputable section
namespace ArticleI
open Finset
open scoped Classical
variable {S T U : Type} [Fintype S] [Fintype T] [Fintype U]

theorem reducedResidue {f p b : ℕ} (fp : p ∣ f) (pb : p ∣ b)
    {u v : ℤ} (e : u ≡ v [ZMOD (↑(f/p) : ℤ)]) (c : ℤ) :
    (b:ℤ)*u-c ≡ (b:ℤ)*v-c [ZMOD (f:ℤ)] := by
  obtain ⟨r,rfl⟩ := pb
  rw [Int.modEq_iff_dvd] at e ⊢
  obtain ⟨k,hk⟩ := e
  refine ⟨(r:ℤ)*k,?_⟩
  have g : (p:ℤ)*↑(f/p) = (f:ℤ) := by exact_mod_cast Nat.mul_div_cancel' fp
  rw [sub_sub_sub_cancel_right,← mul_sub,hk,Nat.cast_mul]
  linear_combination (r:ℤ)*k*g

theorem killFibres {V : Type} [Fintype V] (proj : S → V) (w g : S → ℂ)
    (primitive : ∀ a, ∑ i with proj i = a, w i = 0)
    (same : ∀ i j, proj i = proj j → g i = g j) : ∑ i, w i*g i = 0 := by
  rw [← sum_fiberwise_of_maps_to (g:=proj) (fun _ _ => mem_univ _)]
  apply sum_eq_zero
  intro a _
  by_cases e : ∃ i, proj i = a
  · obtain ⟨i,rfl⟩ := e
    rw [← show (∑ j with proj j = proj i, w j)*g i = 0 by rw [primitive,zero_mul],sum_mul]
    exact sum_congr rfl fun j hj => by rw [same j i (mem_filter.mp hj).2]
  apply sum_eq_zero
  intro i hi
  exact (e ⟨i,(mem_filter.mp hi).2⟩).elim

theorem projectedShift {V : Type} [Fintype V] {f p b : ℕ} (fp : p ∣ f) (pb : p ∣ b)
    (u : S → ℤ) (proj : S → V)
    (same : ∀ i j, proj i = proj j → u i ≡ u j [ZMOD (↑(f/p) : ℤ)])
    (w : S → ℂ) (primitive : ∀ a, ∑ i with proj i = a, w i = 0)
    (c : ℤ) (ψ : ℤ → ℂ) (period : ∀ x y, x ≡ y [ZMOD (f:ℤ)] → ψ x = ψ y)
    (P : Polynomial ℂ) (k : ℕ) :
    ∑ i, w i * (Polynomial.C (ψ ((b:ℤ)*u i-c))*P).coeff k = 0 := by
  apply killFibres proj _ _ primitive
  intro i j h
  rw [period _ _ (reducedResidue fp pb (same i j h) c)]

theorem topConductor (input output : S → ℕ) (active : S → Prop) (v : S → ℂ)
    (top : ∑ i, input i ≤ ∑ i, output i)
    (drop : ∀ i, v i ≠ 0 → output i ≤ input i ∧ (active i → output i < input i))
    (nz : ∏ i, v i ≠ 0) : ∀ i, ¬active i := by
  have h (i) := drop i (prod_ne_zero_iff.mp nz i (mem_univ i))
  intro i hi
  exact top.not_gt (sum_lt_sum (fun j _ => (h j).1) ⟨i,mem_univ _,(h i).2 hi⟩)

theorem tensorEntry (L : S → T → ℂ) (A : S → T → U → ℂ)
    (F : (S → U) → ℂ) (k : S → U)
    (dual : ∀ i j, ∑ t, L i t*A i t j = if j = k i then 1 else 0) :
    (∑ t : S → T, (∏ i, L i (t i)) * ∑ j : S → U, F j * ∏ i, A i (t i) (j i)) = F k := by
  simp only [mul_sum]
  rw [sum_comm]
  have e (j : S → U) :
      ∑ t : S → T, (∏ i, L i (t i)) * (F j * ∏ i, A i (t i) (j i)) =
        F j * ∏ i, (if j i = k i then (1:ℂ) else 0) := by
    simp_rw [← dual]
    rw [Fintype.prod_sum,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [prod_mul_distrib,mul_left_comm]
  simp_rw [e]
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · simp
  intro j _ nj
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nj
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (if_neg hi))

theorem originalSample (w y : S → ℂ) {δ R : ℝ} (pos : 0 < δ)
    (cost : ∑ i, ‖w i‖ ≤ R) (large : δ*R ≤ ‖∑ i, w i*y i‖)
    (nz : ∑ i, w i*y i ≠ 0) : ∃ i, δ ≤ ‖y i‖ := by
  by_contra! h
  obtain ⟨i,hi,n⟩ := exists_ne_zero_of_sum_ne_zero nz
  have lt : ∑ j, ‖w j*y j‖ < ∑ j, ‖w j‖*δ := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,hi,?_⟩
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h j).le (norm_nonneg _)
    rw [norm_mul]
    exact mul_lt_mul_of_pos_left (h i) (norm_pos_iff.mpr (left_ne_zero_of_mul n))
  rw [← sum_mul] at lt
  exact large.not_gt ((norm_sum_le _ _).trans_lt (lt.trans_le
    ((mul_le_mul_of_nonneg_right cost pos.le).trans_eq (mul_comm R δ))))
end ArticleI
