import ArticleOne.I4ContactoAngleArea
open Real Finset
open scoped Classical ENNReal
namespace I4Contacto.Angles

lemma crowded {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β)
    (maps : ∀ i ∈ s, f i ∈ t) {n : ℕ} (big : t.card*n < s.card) :
    ∃ b ∈ t, n < (s.filter fun i => f i = b).card := by
  by_contra! h
  have sub : s ⊆ t.biUnion (fun b => s.filter fun i => f i = b) :=
    fun i hi => mem_biUnion.mpr ⟨f i,maps i hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have le := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum h))
  simp only [sum_const,smul_eq_mul] at le
  exact big.not_ge le

theorem manyBands (B M : Finset ℕ) {a t b : ℝ} (pt : 0 < t) (pb : 0 < b)
    (F : Set (ℝ × ℝ)) (n : ℕ)
    (large : ENNReal.ofReal ((M.card:ℝ)*20*n*(b*t)) < area F)
    (cov : ∀ u ∈ F, ∃ i ∈ B, ∃ m ∈ M, u ∈ cell (a+i*t) t (m*b) b) :
    ∃ m ∈ M, ∃ S ⊆ B, n < S.card ∧
      (∀ i ∈ S, ∃ u ∈ F, u ∈ cell (a+i*t) t (m*b) b) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → i+20 ≤ j := by
  let T := (B ×ˢ M).filter fun z => ∃ u ∈ F, u ∈ cell (a+z.1*t) t (z.2*b) b
  have le := areaCount T (fun z => a+z.1*t) (fun z => z.2*b) pt.le pb.le F (by
    intro u hu
    obtain ⟨i,hi,m,hm,e⟩ := cov u hu
    exact ⟨(i,m),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hm⟩,u,hu,e⟩,e⟩)
  have size : (M ×ˢ range 20).card*n < T.card := by
    rw [card_product,card_range]
    by_contra! h
    exact large.not_ge (le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by exact_mod_cast h) (by positivity))))
  obtain ⟨⟨m,r⟩,mr,h⟩ := crowded T (M ×ˢ range 20) (fun z => (z.2,z.1%20))
    (fun z hz => mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).2,
      mem_range.mpr (Nat.mod_lt _ (by decide))⟩) size
  let S := B.filter fun i => i%20=r ∧ ∃ u ∈ F, u ∈ cell (a+i*t) t (m*b) b
  refine ⟨m,(mem_product.mp mr).1,S,filter_subset _ _,h.trans_le ?_,fun i hi => (mem_filter.mp hi).2.2,?_⟩
  · apply card_le_card_of_injOn Prod.fst
    · rintro ⟨i,k⟩ hk
      obtain ⟨ht,e⟩ := mem_filter.mp hk
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      change k=m at e₁
      subst k
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp ht).1).1,e₂,(mem_filter.mp ht).2⟩
    intro x hx y hy eq
    exact Prod.ext eq ((congrArg Prod.fst (mem_filter.mp hx).2).trans
      (congrArg Prod.fst (mem_filter.mp hy).2).symm)
  intro i hi j hj lt
  have e := (mem_filter.mp hi).2.1
  have g := (mem_filter.mp hj).2.1
  omega
