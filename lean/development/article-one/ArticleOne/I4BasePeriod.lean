import ArticleOne.I4BaseWave
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset
open scoped Classical

theorem block (f : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 ≤ a)
    (bound : ∀ i, f i ≤ 1) (per : ∀ i, f (d+i) = f i)
    (avg : ∑ i ∈ range d, f i = d*a) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ n*a+d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < d
    · have l := sum_le_sum (s := range n) (fun i _ => bound i)
      simp at l
      exact l.trans ((Nat.cast_le.mpr h.le).trans (le_add_of_nonneg_left (by positivity)))
    · have t := ih (n-d) (by omega)
      have e : d + (n-d) = n := by omega
      have u : (d:ℝ) + ↑(n-d) = n := by exact_mod_cast e
      rw [← e,sum_range_add,avg]
      simp_rw [per]
      rw [Nat.cast_add,add_mul]
      linarith

variable {k : ℕ} {A B U : Alphabet}
theorem repeatWave (h : A ⊆ U) (n : ℕ) :
    wave k A (modulus U+n) = wave k A n := by
  apply prod_congr rfl
  intro p hp
  have t : p ∣ modulus U := dvd_prod_of_mem id (h hp)
  rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr t,zero_add]

theorem waveBound (h : ∀ p ∈ A, Legal k p) (n : ℕ) : |wave k A n| ≤ 1 := by
  rw [wave,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p t => testBound (h p t) _

theorem waveSum (h : ∀ p ∈ A ∪ B, Legal k p) (n : ℕ) :
    ∑ i ∈ range n, wave k A i * wave k B i ≤
      n * (if A = B then mass A else 0) + modulus (A ∪ B) := by
  have a : ∀ p ∈ A, Legal k p := fun p t => h p (mem_union_left _ t)
  have b : ∀ p ∈ B, Legal k p := fun p t => h p (mem_union_right _ t)
  refine block _ (modulus (A ∪ B)) (prod_pos fun p t => (h p t).1.pos) _ ?_ ?_ ?_ (orthogonal h) n
  · split
    · exact (prod_pos fun p t => (weightBounds (a p t)).1).le
    · exact le_rfl
  · intro i
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_one₀ (waveBound a i) (abs_nonneg _) (waveBound b i)
  · intro i
    rw [repeatWave (show A ⊆ A ∪ B from subset_union_left),
      repeatWave (show B ⊆ A ∪ B from subset_union_right)]
end I4Base.Moduli
