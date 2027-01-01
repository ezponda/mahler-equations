import ArticleOne.I4DescensoCRT
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Layout
noncomputable section

structure Catalogue (S : Alphabet) (budget N : ℕ) where
  P : ℕ → Polynomial ℤ
  mass : ℕ
  good : ∀ H, 0 < H → 0 < (P H).coeff 0 ∧
    (P H).natDegree ≤ (∏ p ∈ S, p^(N+1))*(budget+1) ∧ filterMass (P H) ≤ mass ∧
    (∀ e ∈ (P H).support, e ≠ 0 → ∀ p ∈ S,
        e * (H / p^H.factorization p) ≡ 1 [MOD p^(N+1)]) ∧
    ∀ {I : Type} (A : Finset I) (f s k : I → ℕ) (u : I → ℕ → ℚ),
      (∀ i ∈ A, 0 < s i) → (∀ i ∈ A, f i * s i ∣ H) →
      (∀ i ∈ A, ∀ n : ℕ, u i (n+f i) = u i n) →
      (∑ i ∈ A, (k i+1)) ≤ budget →
      ∀ n, coeff n (W (P H) H * ∏ i ∈ A, periodic (s i) (k i) (u i)) ≠ 0 →
        n ≤ H * (P H).natDegree

theorem catalogue (S : Alphabet) (hs : PrimeSet S) (budget N : ℕ) :
    Nonempty (Catalogue S budget N) := by
  obtain ⟨B,h⟩ := crtClear S hs budget N
  choose p hp using h
  refine ⟨⟨fun H => if hn : 0 < H then p H hn else 0,B,?_⟩⟩
  intro H hH
  simpa [hH] using hp H hH

variable {N B D budget R : ℕ} {S : Alphabet}
structure Fibre (cat : Catalogue S budget R) (F : Factors N) (s : Slots N) (j : Fin N) where
  box : Fin N
  mem : box ∈ s.filter (fun k => F.group k = j)
  height : 0 < F.r box
  filterEq : F.f box = W (cat.P (F.r box)) (F.r box)
  period : Fin N → ℕ
  order : Fin N → ℕ
  u : Fin N → ℕ → ℚ
  copies : ∀ k ∈ (s.filter (fun k => F.group k = j)).erase box,
    F.f k = periodic (F.r k) (order k) (u k) ∧ 0 < F.r k ∧
    period k * F.r k ∣ F.r box ∧ ∀ n, u k (n + period k) = u k n
  poles : (∑ k ∈ (s.filter (fun k => F.group k = j)).erase box, (order k+1)) ≤ budget
  limit : F.r box * (cat.P (F.r box)).natDegree ≤ F.limit j

theorem clearSide (cat : Catalogue S budget R) (F : Factors N) (s : Slots N) (U : ℕ)
    (fibres : ∀ j, U ≤ F.limit j ∨ Nonempty (Fibre cat F s j) ∨
      s.filter (fun k => F.group k = j) = ∅ ∨ (∃ k, s.filter (fun k => F.group k = j) = {k} ∧
        (∀ d, coeff d (F.f k) ≠ 0 → d = F.r k) ∧ F.r k ≤ F.limit j)) : cleared F s U := by
  intro j d hd nz
  rcases fibres j with easy | hb | empty | single
  · exact hd.trans easy
  · obtain ⟨b⟩ := hb
    let A := (s.filter (fun k => F.group k = j)).erase b.box
    have e : side F (s.filter (fun k => F.group k = j)) =
        W (cat.P (F.r b.box)) (F.r b.box) *
          ∏ k ∈ A, periodic (F.r k) (b.order k) (b.u k) := by
      unfold side
      rw [← mul_prod_erase _ _ b.mem,b.filterEq]
      exact congrArg (_ * ·) (prod_congr rfl fun k hk => (b.copies k hk).1)
    rw [e] at nz
    exact ((cat.good _ b.height).2.2.2.2 A b.period F.r b.order b.u
      (fun k hk => (b.copies k hk).2.1) (fun k hk => (b.copies k hk).2.2.1)
      (fun k hk => (b.copies k hk).2.2.2) b.poles d nz).trans b.limit
  · by_cases eq : d = 0
    · simp [eq]
    · simp [empty,side,coeff_one,eq] at nz

  · obtain ⟨k,eq,h,le⟩ := single
    rw [side,eq,prod_singleton] at nz
    exact (h d nz).le.trans le

def bySign (s boxes : Slots N) (d h : Fin N) (positive : Fin N → Prop)
    [DecidablePred positive] (dh : d ≠ h) (hd : d ∉ s) (hh : h ∉ s)
    (nb : boxes.card ≤ B) (nc : (s \ boxes).card ≤ D) : Layout N B D where
  P := s.filter positive
  M := s.filter fun k => ¬ positive k
  dis := disjoint_left.mpr fun _ hp hm => (mem_filter.mp hm).2 (mem_filter.mp hp).2
  d := d
  h := h
  dh := dh
  fresh := by rw [filter_union_filter_not_eq]; exact hd
  off := by rw [filter_union_filter_not_eq]; exact hh
  boxes := boxes
  num := nb
  copies := by rw [filter_union_filter_not_eq]; exact nc

end
end I4Descenso
