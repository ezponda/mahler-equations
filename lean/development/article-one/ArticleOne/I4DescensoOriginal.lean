import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoAssign
namespace I4Descenso.Plan
open ArticleI Finset PowerSeries Layout Filter
open scoped Classical
noncomputable section
variable {N B D budget R : ℕ} {S : Alphabet} {Q u w cut : ℕ} {ρ C : ℝ}
variable (p : Plan N B D) (cat : Catalogue S budget R)

def part (S : Alphabet) (Q U : ℕ) (b : Bool) (k : Fin N) :=
  ∑ s ∈ p.choices S Q U b k, p.seed k s

def series (S : Alphabet) (k : Fin N) : PS :=
  PowerSeries.mk fun n => ∑ s ∈ allowed S n, coeff n (p.seed k s)

theorem trunc (S : Alphabet) (Q U : ℕ) (k : Fin N) :
    Low U (p.part S Q U true k + p.part S Q U false k) (p.series S k) := by
  intro n hn
  unfold part choices series
  rw [map_add,map_sum,map_sum,coeff_mk]
  have e : (allowed S U).filter (fun s => decide (p.positive Q k s) = false) =
      (allowed S U).filter (fun s => ¬ decide (p.positive Q k s) = true) := by
    ext; simp
  rw [e,sum_filter_add_sum_filter_not]
  symm
  have sub : allowed S n ⊆ allowed S U := filter_subset_filter _ (range_mono (by omega))
  apply sum_subset sub
  intro s hs notmem
  have gt : n < s := by
    by_contra! h
    exact notmem (mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hs).2⟩)
  by_contra nz
  have ne : n ≠ 0 := by
    by_cases h : p.f k = 0
    · have := p.single k s n h nz; omega
    · simp only [seed,h,ite_false] at nz
      exact (periodicSupport nz).2
  exact gt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (p.supportSeed k s n nz))

theorem sideEq {U : ℕ} {s : Slots N} {b : Bool} (hs : s ⊆ p.seeds)
    (a : Fin N → ℕ) (v : Fin N → Option ℕ) (ev : ∀ k ∈ s, v k = some (a k)) :
    side (p.factors cat U a) (p.slots Q b s) =
      p.J cat Q b * selected s v p.seed := by
  have dis : Disjoint (p.boxesOn Q b) s := p.dis.mono (filter_subset _ _) hs
  rw [side,slots,prod_union dis,J,selected]
  congr 1
  · exact prod_congr rfl fun k hk => by simp [factors,(mem_filter.mp hk).1]
  · exact prod_congr rfl fun k hk => by simp [factors,p.notBox (hs hk),ev k hk]

theorem combined [ExternalInput.Evertse] (S : Alphabet) (hs : PrimeSet S) (B D N : ℕ)
    (ρ C : ℝ) (hp : 0 < ρ) (hc : 1 ≤ C) (tiny : (2*(D:ℝ)+5)*ρ < 1/2)
    (cat : Catalogue S budget R) :
    ∀ᶠ Q : ℕ in atTop, ∀ {u w cut : ℕ} (p : Plan N B D),
    Geometry p cat Q u w cut ρ C →
    Copies (u*Q) w ((p.J cat Q true * p.J cat Q false) * ∏ k ∈ p.seeds, p.series S k)
      (PowerSeries.C (coeff 0 (p.J cat Q false)) *
        translate p.seeds (u*Q) (p.J cat Q true) (p.part S Q (u*Q+w) true) (p.series S)) := by
  filter_upwards [groupedExpansion S hs B D N ρ C hp hc tiny] with Q step
  intro u w cut p geo
  let U := u*Q+w
  let plus := p.part S Q U true
  let minus := p.part S Q U false
  have high (k) (hk : k ∈ p.seeds) : ∀ n, coeff n (plus k) ≠ 0 → w < n := by
    apply highSum
    intro s h n nz
    have big := largeSeed geo hk h
    by_cases e : p.f k = 0
    · rwa [p.single k s n e nz]
    · simp only [seed,e,ite_false] at nz
      have z := periodicSupport nz
      exact big.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero z.2) z.1)
  have filterHigh : ∀ n, coeff n (p.J cat Q false) ≠ 0 → n ≠ 0 → w < n := by
    apply highProduct
    intro k hk n nz ne
    exact (geo.high _ (mem_filter.mp hk).1).trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (Wsupport nz).1)
  have pair (t : Slots N) (ht : t ⊆ p.seeds) :
      Copies (u*Q) w ((p.J cat Q true * ∏ k ∈ t, plus k) *
        (p.J cat Q false * ∏ k ∈ p.seeds \ t, minus k))
        (coeff (u*Q) (p.J cat Q true * ∏ k ∈ t, plus k) •
         (p.J cat Q false * ∏ k ∈ p.seeds \ t, minus k)) := by
    apply choosePair t (p.seeds \ t) (p.choices S Q U true) (p.choices S Q U false) p.seed
    intro b c hb hc n lo hi i le pn mn
    let a := fun k => if k ∈ t then (b k).getD 0 else (c k).getD 0
    have left (k) (h : k ∈ t) : b k = some (a k) ∧ a k ∈ p.choices S Q U true k := by
      obtain ⟨s,hs,e⟩ := hb k h
      simp [a,h,e,hs]
    have right (k) (h : k ∈ p.seeds \ t) : c k = some (a k) ∧ a k ∈ p.choices S Q U false k := by
      obtain ⟨s,hs,e⟩ := hc k h
      simp [a,(mem_sdiff.mp h).2,e,hs]
    have ass := assign geo t ht a (fun k h => (left k h).2) (fun k h => (right k h).2)
    rw [← p.sideEq cat (U := U) ht a b (fun k h => (left k h).1)] at pn
    rw [← p.sideEq cat (U := U) sdiff_subset a c (fun k h => (right k h).1)] at mn
    obtain ⟨e⟩ := step ass.localData lo hi le pn mn
    exact e.center le hi
  apply (regroup _ _ _ _ _ high filterHigh pair).low
  · exact (show Low U _ _ from Low.mul (fun _ _ => rfl)
      (Low.prod p.seeds _ _ (fun k _ => p.trunc S Q U k)))
  · apply Low.mul (fun _ _ => rfl)
    intro n hn
    rw [translate,translate,map_sum,map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_smul,map_smul]
    exact congrArg (_ • ·) (Low.prod (p.seeds \ t) _ _ (fun k _ => p.trunc S Q U k) n (by unfold U; omega))
end
end I4Descenso.Plan
