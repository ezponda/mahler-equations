import ArticleOne.I4DescensoPlan
namespace I4Descenso.Plan
open ArticleI Finset PowerSeries Layout
open scoped Classical
noncomputable section
variable {N B D budget R : ℕ} {S : Alphabet} {Q u w cut : ℕ} {ρ C : ℝ}
variable {p : Plan N B D} {cat : Catalogue S budget R}

structure Geometry (p : Plan N B D) (cat : Catalogue S budget R)
    (Q u w cut : ℕ) (ρ C : ℝ) : Prop where
  pos : 0 < Q
  up : 0 < u
  base : Q.primeFactors ⊆ S
  center : (u:ℝ) ≤ C*(Q:ℝ)^ρ
  offset : (w:ℝ) ≤ C*(Q:ℝ)^ρ
  gap : w ≤ cut
  margin : (cut:ℝ) ≤ (Q:ℝ)^((1:ℝ)/2+ρ)
  deg : ((∏ q ∈ S, q^(R+1))*(budget+1) : ℕ) ≤ C
  poles : ∑ k ∈ p.seeds, (p.order k+1) ≤ budget
  smooth : ∀ j ∈ p.boxes, (p.H j).primeFactors ⊆ S
  high : ∀ j ∈ p.boxes, w < p.H j
  small : ∀ j ∈ p.boxes, p.H j ^ 2 < Q → p.H j * (cat.P (p.H j)).natDegree ≤ cut
  root : ∀ s : ℕ, Q ≤ s^2 → w < s
  below : ∀ s : ℕ, s^2 < Q → s ≤ cut
  interior : ∀ k ∈ p.seeds, ∀ s ∈ allowed S (u*Q+w), p.owner k s ≠ k →
    (p.H (p.owner k s):ℝ) ≤ (Q:ℝ)^(2*ρ)*s ∧ (Q ≤ p.H (p.owner k s)^2 → w < s)
  exterior : ∀ k ∈ p.seeds, ∀ s ∈ allowed S (u*Q+w), p.owner k s = k → p.f k ≠ 0 →
    w < s ∧ (↑(u*Q+w):ℝ) ≤ C*(Q:ℝ)^(2*ρ)*s

variable (geo : Geometry p cat Q u w cut ρ C)
include geo

theorem largeSeed {k s} (hk : k ∈ p.seeds) (hs : s ∈ p.choices S Q (u*Q+w) true k) :
    w < s := by
  obtain ⟨mem,h⟩ := mem_filter.mp hs
  have a : p.positive Q k s := of_decide_eq_true h
  unfold positive at a
  split at a
  · next free =>
    rcases a with reg|e
    · exact (geo.exterior k hk s mem free reg).1
    · exact geo.root s e
  · next ne => exact (geo.interior k hk s mem ne).2 a

theorem assign (t : Slots N) (ht : t ⊆ p.seeds) (a : Fin N → ℕ)
    (ok : ∀ k ∈ t, a k ∈ p.choices S Q (u*Q+w) true k)
    (om : ∀ k ∈ p.seeds \ t, a k ∈ p.choices S Q (u*Q+w) false k) :
    Assigned cat (p.layout Q t ht) (p.factors cat (u*Q+w) a) Q u w cut ρ C := by
  have pos := fun j hj => Nat.zero_lt_of_lt (geo.high j hj)
  have both (k) (hk : k ∈ p.seeds) : a k ∈ allowed S (u*Q+w) := by
    by_cases h : k ∈ t
    · exact (mem_filter.mp (ok k h)).1
    · exact (mem_filter.mp (om k (mem_sdiff.mpr ⟨hk,h⟩))).1
  have sub : (p.layout Q t ht).P ∪ (p.layout Q t ht).M ⊆ p.boxes ∪ p.seeds :=
    union_subset (p.subsetOn Q true t ht) (p.subsetOn Q false _ sdiff_subset)
  refine ⟨geo.pos,geo.up,geo.base,?_,geo.center,geo.offset,geo.gap,geo.margin,?_,?_,
    geo.deg,?_,?_,p.fit cat pos geo.poles ht ok,p.fit cat pos geo.poles sdiff_subset om⟩
  · intro k hk
    rcases mem_union.mp (sub hk) with box|seed
    · simpa [factors,box] using geo.smooth k box
    · simpa [factors,p.notBox seed] using (mem_filter.mp (both k seed)).2.2
  · intro k hk
    rcases mem_union.mp hk with h|h
    · have b := (mem_filter.mp h).1
      simpa [factors,b] using geo.high k b
    · simpa [factors,p.notBox (ht h)] using largeSeed geo (ht h) (ok k h)
  · intro k hk
    rcases mem_union.mp hk with h|h
    · obtain ⟨box,neg⟩ := mem_filter.mp h
      simpa [factors,box] using geo.small k box (lt_of_not_ge (of_decide_eq_false neg))
    · have seed := (mem_sdiff.mp h).1
      have neg : ¬ p.positive Q k (a k) := of_decide_eq_false (mem_filter.mp (om k h)).2
      have nb := p.notBox seed
      unfold positive at neg
      split at neg
      · next free =>
        push Not at neg
        simpa [factors,nb,free,neg.1] using geo.below _ neg.2
      · next ne =>
        have box := ((p.whereAt k seed _).resolve_left ne).1
        simpa [factors,nb,box] using geo.small _ box (lt_of_not_ge neg)
  · intro k hk
    change k ∈ p.boxes at hk
    simp [factors,hk,filt,geo.high k hk]
  · intro k hk
    obtain ⟨mem,nb⟩ := mem_sdiff.mp hk
    change k ∉ p.boxes at nb
    have seed := (mem_union.mp (sub mem)).resolve_left nb
    by_cases e : p.f k = 0
    · exact Or.inr (Or.inr (by simpa [factors,nb] using p.single k (a k) (e := e)))
    by_cases free : p.owner k (a k) = k
    · exact Or.inr (Or.inl (by simpa [factors,nb] using (geo.exterior k seed _ (both k seed) free e).2))
    have box := ((p.whereAt k seed _).resolve_left free).1
    have d := (cat.good _ (pos _ box)).2.1
    have dc := (Nat.cast_le.mpr d).trans geo.deg
    have ratio := (geo.interior k seed _ (both k seed) free).1
    left
    simp only [factors,nb,ite_false,box,ite_true,Nat.cast_mul]
    exact (mul_le_mul ratio dc (by positivity) (by positivity)).trans_eq (by ring)
end
end I4Descenso.Plan
