import ArticleOne.I4ContactoTriangles
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
open scoped Classical
namespace I4Contacto

theorem commonScale {α σ ι : Type*} (angles : Finset α) (scales : Finset σ)
    (supports : Finset ι) (cost : ι → ℕ) (fail : α → ι → Finset σ)
    (nonempty : angles.Nonempty)
    (many : 2 * ∑ i ∈ supports, cost i < scales.card)
    (bound : ∀ a ∈ angles, ∀ i ∈ supports, (fail a i).card ≤ cost i) :
    ∃ j ∈ scales, angles.card < 2*(angles.filter
      (fun a => ∀ i ∈ supports, j ∉ fail a i)).card := by
  let good := fun (a : α) (j : σ) => ∀ i ∈ supports, j ∉ fail a i
  have row (a : α) (ha : a ∈ angles) :
      scales.card < 2 * ∑ j ∈ scales, if good a j then 1 else 0 := by
    have le : (scales.filter (fun j => ¬ good a j)).card ≤ ∑ i ∈ supports, cost i := by
      apply le_trans (b := (supports.biUnion (fail a)).card)
      · apply card_le_card
        intro j hj
        have h := (mem_filter.mp hj).2
        unfold good at h
        push Not at h
        exact mem_biUnion.mpr h
      exact card_biUnion_le.trans (sum_le_sum (bound a ha))
    have := card_filter_add_card_filter_not (s := scales) (good a)
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    change scales.card < 2 * (scales.filter (good a)).card
    omega
  by_contra! h
  have lt := sum_lt_sum_of_nonempty nonempty row
  rw [← mul_sum,sum_comm,mul_sum] at lt
  have le : (∑ j ∈ scales, 2 * ∑ a ∈ angles, if good a j then 1 else 0) ≤
      ∑ _j ∈ scales, angles.card := by
    apply sum_le_sum
    intro j hj
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    exact h j hj
  have bad := lt.trans_le le
  simp [mul_comm] at bad
