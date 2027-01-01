import ArticleOne.I4ContactoEffectiveTransfer
open Finset
open scoped Classical
namespace I4Contacto.Effective

def hit (S : Finset ℤ) (A : Finset ℤ) (x : ℤ) := S.filter fun j => x-j ∈ A

lemma incidences (S A U : Finset ℤ) (incl : ∀ j ∈ S, ∀ a ∈ A, j+a ∈ U) :
    ∑ x ∈ U, (hit S A x).card = S.card*A.card := by
  simp only [hit,card_filter]
  rw [sum_comm]
  suffices ∀ j ∈ S, ∑ x ∈ U, (if x-j ∈ A then 1 else 0 : ℕ) = A.card by
    rw [sum_congr rfl this,sum_const,smul_eq_mul]
  intro j hj
  rw [← card_filter]
  apply card_bij (fun x _ => x-j)
  · exact fun _ h => (mem_filter.mp h).2
  · intro x _ y _ e; omega
  · intro y hy
    exact ⟨j+y,mem_filter.mpr ⟨incl j hj y hy,by simpa⟩,by ring⟩

lemma pivot (S A B : Finset ℤ) (non : S.Nonempty) (pos : A.Nonempty)
    {K : ℕ} (size : B.card ≤ K*A.card) :
    ∃ x : ℤ, (hit S A x).Nonempty ∧ (hit S B x).card ≤ K*(hit S A x).card := by
  let U := S.biUnion fun j => (A ∪ B).image (j+·)
  have incl (j) (hj : j ∈ S) (a) (ha : a ∈ A ∪ B) : j+a ∈ U :=
    mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ ha⟩
  have ha := incidences S A U fun j hj a h => incl j hj a (mem_union_left _ h)
  have hb := incidences S B U fun j hj a h => incl j hj a (mem_union_right _ h)
  by_contra! h
  have bad : ∑ x ∈ U, K*(hit S A x).card < ∑ x ∈ U, (hit S B x).card := by
    apply sum_lt_sum
    · intro x _
      by_cases e : (hit S A x).Nonempty
      · exact (h x e).le
      simp [not_nonempty_iff_eq_empty.mp e]
    obtain ⟨j,hj⟩ := non
    obtain ⟨a,ma⟩ := pos
    exact ⟨j+a,incl j hj a (mem_union_left _ ma),h _ ⟨j,mem_filter.mpr ⟨hj,by simpa⟩⟩⟩
  rw [← mul_sum,ha,hb,mul_left_comm] at bad
  exact bad.not_ge (Nat.mul_le_mul_left _ size)
