import ArticleOne.I4Descenso
namespace I4Descenso
open Finset
variable {ι : Type*}

/-- The distinguished term -x is implicit. The remaining signed list
includes -h if nonzero. A proper subsum representing x would contradict
minimality, as would its complementary zero subsum. -/
theorem minimalBlock (s : Finset ι) (y : ι → ℤ) (x : ℕ)
    (eq : ∑ i ∈ s, y i = x) :
    ∃ b ⊆ s, ∑ i ∈ b, y i = x ∧ ∀ a ⊂ b, ∑ i ∈ a, y i ≠ x := by
  classical
  let candidates := s.powerset.filter fun b => ∑ i ∈ b, y i = x
  have hs : s ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),eq⟩
  obtain ⟨b,hb,hm⟩ := candidates.exists_min_image card ⟨s,hs⟩
  obtain ⟨sub,he⟩ := mem_filter.mp hb
  refine ⟨b,mem_powerset.mp sub,he,?_⟩
  intro a ha ea
  have mem : a ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (ha.1.trans (mem_powerset.mp sub)),ea⟩
  exact (not_lt_of_ge (hm a mem)) (card_lt_card ha)

/-- evLarge is the pending consequence of Minimal sums (ev).
Only the terms in the minimal block need its lower bound. -/
theorem separate (s p : Finset ι) (y : ι → ℤ) (x w n i : ℕ) (cut : ℤ)
    (eq : ∑ k ∈ s, y k = x) (plus : ∑ k ∈ p, y k = i)
    (big : ∀ k ∈ p, (w : ℤ) < y k)
    (small : ∀ k ∈ s, k ∉ p → |y k| ≤ cut)
    (evLarge : ∀ b ⊆ s, ∑ k ∈ b, y k = x →
      (∀ a ⊂ b, ∑ k ∈ a, y k ≠ x) → ∀ k ∈ b, cut < |y k|)
    (hin : i ≤ n) (hn : n ≤ x+w) : i = x := by
  classical
  obtain ⟨b,sub,he,hm⟩ := minimalBlock s y x eq
  have bp : b ⊆ p := by
    intro k hk
    by_contra h
    exact (not_lt_of_ge (small k (sub hk) h)) (evLarge b sub he hm k hk)
  by_cases same : b = p
  · rw [same,plus] at he
    exact_mod_cast he
  obtain ⟨k,hk,hb⟩ := Set.not_subset.mp (show ¬ (p : Set ι) ⊆ b from
    fun h => same (Subset.antisymm bp h))
  have mem : k ∈ p \ b := mem_sdiff.mpr ⟨hk,hb⟩
  have hsum : y k ≤ ∑ j ∈ p \ b, y j :=
    single_le_sum (f := y) (fun j hj => le_trans (Int.natCast_nonneg w)
      (big j (mem_sdiff.mp hj).1).le) mem
  have add := sum_sdiff bp (f := y)
  rw [plus,he] at add
  have := big k hk
  omega

theorem noZeroSubsum (b : Finset ι) (y : ι → ℤ) (x : ℕ)
    (he : ∑ k ∈ b, y k = x) (hm : ∀ a ⊂ b, ∑ k ∈ a, y k ≠ x)
    (a : Finset ι) (sub : a ⊆ b) (ha : a.Nonempty) : ∑ k ∈ a, y k ≠ 0 := by
  classical
  intro zero
  have add := sum_sdiff sub (f := y)
  rw [zero,add_zero,he] at add
  obtain ⟨k,hk⟩ := ha
  exact hm (b \ a) ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (sub hk))).2 hk⟩ add

/-- Raw support data for a nonzero summand. Counting the factors
outside S and invoking Evertse are still required to supply evLarge. -/
structure Expansion (x w n i : ℕ) where
  length : ℕ
  s : Finset (Fin length)
  p : Finset (Fin length)
  y : Fin length → ℤ
  cut : ℤ
  eq : ∑ k ∈ s, y k = x
  plus : ∑ k ∈ p, y k = i
  big : ∀ k ∈ p, (w : ℤ) < y k
  small : ∀ k ∈ s, k ∉ p → |y k| ≤ cut
  evLarge : ∀ b ⊆ s, ∑ k ∈ b, y k = x →
    (∀ a ⊂ b, ∑ k ∈ a, y k ≠ x) →
    (∀ a ⊆ b, a.Nonempty → ∑ k ∈ a, y k ≠ 0) → ∀ k ∈ b, cut < |y k|

theorem Expansion.center {x w n i : ℕ} (e : Expansion x w n i) (hi : i ≤ n)
    (hn : n ≤ x+w) : i = x :=
  separate e.s e.p e.y x w n i e.cut e.eq e.plus e.big e.small
    (fun b sub he hm => e.evLarge b sub he hm (noZeroSubsum b e.y x he hm)) hi hn
end I4Descenso
