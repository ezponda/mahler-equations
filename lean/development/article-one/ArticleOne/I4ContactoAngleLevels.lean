import ArticleOne.I4ContactoAnglePositive
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
variable {Y W D a b : ℝ}

theorem levelCard (py : 0 ≤ Y) (pa : 0 ≤ a) (pw : 0 ≤ W) (pd : 0 ≤ D) (pb : 0 < b) :
    ((levels Y W D a b).card:ℝ)*b ≤ D+a+W+2*b := by
  let s := levels Y W D a b
  by_cases e : s.Nonempty
  · let m := s.min' e
    have low : Y ≤ (m:ℝ)*b := (mem_filter.mp (min'_mem s e)).2
    let N := ⌊(Y+D+a+W+b)/b⌋₊
    have bound (i) (hi : i ∈ s) : i ≤ N := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have sub : s ⊆ Icc m N := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,bound i hi⟩
    have c := card_le_card sub
    rw [Nat.card_Icc] at c
    have mn := bound m (min'_mem s e)
    have z : ((levels Y W D a b).card:ℝ)+m ≤ N+1 := by exact_mod_cast (show s.card+m ≤ N+1 by omega)
    have h : (N:ℝ)*b ≤ Y+D+a+W+b := (le_div_iff₀ pb).mp (Nat.floor_le (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_right z pb.le,h,low]
  change (s.card:ℝ)*b ≤ _
  rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,zero_mul]
  positivity

theorem levelRange (py : 0 ≤ Y) (pa : 0 ≤ a) (pw : 0 ≤ W) (pd : 0 ≤ D) (pb : 0 < b)
    {m : ℕ} (hm : m ∈ levels Y W D a b) :
    Y ≤ (m:ℝ)*b ∧ (m:ℝ)*b ≤ Y+D+a+W+b := by
  obtain ⟨u,v⟩ := mem_filter.mp hm
  refine ⟨v,(le_div_iff₀ pb).mp ?_⟩
  exact le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp u))) (Nat.floor_le (by positivity))
