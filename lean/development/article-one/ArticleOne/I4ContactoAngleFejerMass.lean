import ArticleOne.I4ContactoAngleFejerProduct
import Mathlib.Algebra.Order.Chebyshev
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def pairMean {α : Type} [Fintype α] (f : α → α → ℝ) : ℝ :=
  ((Fintype.card α:ℝ)⁻¹)^2 * ∑ a, ∑ b, f a b

theorem pairMean_collision {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (key : α → β) :
    (Fintype.card β:ℝ)⁻¹ ≤ pairMean (fun a b => if key a = key b then 1 else 0) := by
  let F (i : β) := ((univ.filter fun a => key a = i).card:ℝ)
  have fsum : ∑ i, F i = Fintype.card α := by
    unfold F
    exact_mod_cast (show ∑ i : β, (univ.filter fun a => key a = i).card = Fintype.card α by
      rw [sum_card_fiberwise_eq_card_filter (univ : Finset α) (univ : Finset β) key]
      simp)
  have count : ∑ i, (F i)^2 = ∑ a : α, ∑ b : α, if key a = key b then (1:ℝ) else 0 := by
    have e (i : β) : (F i)^2 = ∑ a ∈ (univ.filter fun a => key a = i), F i := by
      rw [sum_const,nsmul_eq_mul,sq]
    simp_rw [e,Finset.sum_fiberwise' univ key F]
    apply sum_congr rfl
    intro a _
    unfold F
    simp_rw [show ∀ b, key a = key b ↔ key b = key a from fun _ => eq_comm]
    rw [← sum_filter]
    simp
  have c := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=F)
  simp only [fsum,count,card_univ] at c
  have pa : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  have pb : 0 < (Fintype.card β:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold pairMean
  have z := (mul_le_mul_of_nonneg_left c
    (show 0 ≤ (Fintype.card β:ℝ)⁻¹*((Fintype.card α:ℝ)⁻¹)^2 by positivity))
  convert z using 1 <;> field_simp [pa.ne',pb.ne'] <;> ring

theorem pairMean_fejerProduct {ι : Type} [Fintype ι] {m n : ℕ} (R : ι → ℕ) (θ : ℝ) :
    pairMean (fun a b : Fin n => fejerProduct m R (((a.val:ℝ)-b.val)*θ)) =
      pairMean (fun a b : ι → Fin m => fejer n ((productFrequency R a-productFrequency R b:ℤ)*θ)) := by
  apply Complex.ofReal_injective
  simp only [pairMean,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sum,Fintype.card_fin,fejer_expansion,fejerProduct_expansion]
  simp_rw [← mul_sum]
  rw [mul_left_comm]
  congr 2
  let f (x y : Fin n) (a b : ι → Fin m) :=
    phaseExp ((productFrequency R a-productFrequency R b:ℤ)*(((x.val:ℝ)-y.val)*θ))
  have eq (x y : Fin n) (a b : ι → Fin m) :
      phaseExp (((x.val:ℝ)-y.val)*((productFrequency R a-productFrequency R b:ℤ)*θ)) =
        f x y a b := by unfold f; congr 1; ring
  simp only [eq]
  change (∑ x, ∑ y, ∑ a, ∑ b, f x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b
  calc
    _ = ∑ x, ∑ a, ∑ b, ∑ y, f x y a b := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      exact sum_comm

theorem fejerMass {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (R : ι → ℕ) (θ : ℝ) (key : (ι → Fin m) → β)
    (collision : ∀ a b, key a = key b → productFrequency R a = productFrequency R b) :
    (Fintype.card β:ℝ)⁻¹ ≤
      pairMean (fun a b : Fin n => fejerProduct m R (((a.val:ℝ)-b.val)*θ)) := by
  let : Nonempty (ι → Fin m) := ⟨fun _ => ⟨0,hm⟩⟩
  rw [pairMean_fejerProduct]
  refine (pairMean_collision key).trans ?_
  unfold pairMean
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_)
    (sq_nonneg _)
  dsimp only
  split
  · rw [collision _ _ (by assumption), sub_self, Int.cast_zero, zero_mul,fejer_zero hn]
  exact fejer_nonneg _ _
