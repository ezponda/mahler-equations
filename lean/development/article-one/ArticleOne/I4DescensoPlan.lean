import ArticleOne.I4DescensoCover
import ArticleOne.I4DescensoChoose
namespace I4Descenso
open ArticleI Finset PowerSeries Layout
noncomputable section

structure Plan (N B D : ℕ) where
  boxes : Slots N
  seeds : Slots N
  dis : Disjoint boxes seeds
  d : Fin N
  h : Fin N
  dh : d ≠ h
  hd : d ∉ boxes ∪ seeds
  hh : h ∉ boxes ∪ seeds
  nb : boxes.card ≤ B
  ns : seeds.card ≤ D
  H : Fin N → ℕ
  f : Fin N → ℕ
  order : Fin N → ℕ
  psi : Fin N → ℕ → ℕ → ℚ
  /-- f=0 labels the polynomial seed E. -/
  periodicity : ∀ k ∈ seeds, ∀ s n, psi k s (n+f k) = psi k s n
  owner : Fin N → ℕ → Fin N
  /-- owner = k for a free copy. -/
  whereAt : ∀ k ∈ seeds, ∀ s, owner k s = k ∨
    (owner k s ∈ boxes ∧ f k ≠ 0 ∧ f k * s ∣ H (owner k s))

variable {N B D budget R : ℕ} {S : Alphabet}
namespace Plan
variable (p : Plan N B D)

def seed (k : Fin N) (s : ℕ) : PS :=
  if p.f k = 0 then monomial s (p.psi k s 1) else periodic s (p.order k) (p.psi k s)

theorem supportSeed (k : Fin N) (s n : ℕ) (nz : coeff n (p.seed k s) ≠ 0) : s ∣ n := by
  unfold seed at nz
  split at nz
  · rw [coeff_monomial] at nz
    split at nz
    · next eq => subst n; exact dvd_refl _
    · contradiction
  · exact (periodicSupport nz).1

theorem single (k : Fin N) (s n : ℕ) (e : p.f k = 0) (nz : coeff n (p.seed k s) ≠ 0) :
    n = s := by
  by_contra ne
  simp [seed,e,coeff_monomial,ne] at nz

def positive (Q : ℕ) (k : Fin N) (s : ℕ) : Prop :=
  if p.owner k s = k then p.f k ≠ 0 ∨ Q ≤ s^2 else Q ≤ p.H (p.owner k s)^2

open scoped Classical in
def boxesOn (Q : ℕ) (b : Bool) := p.boxes.filter fun k => decide (Q ≤ p.H k ^ 2) = b

def allowed (S : Alphabet) (U : ℕ) := (range (U+1)).filter fun s => 0 < s ∧ s.primeFactors ⊆ S

open scoped Classical in
def choices (S : Alphabet) (Q U : ℕ) (b : Bool) (k : Fin N) :=
  (allowed S U).filter fun s => decide (p.positive Q k s) = b

def filt (cat : Catalogue S budget R) (k : Fin N) := W (cat.P (p.H k)) (p.H k)
def J (cat : Catalogue S budget R) (Q : ℕ) (b : Bool) :=
  ∏ k ∈ p.boxesOn Q b, p.filt cat k

def factors (cat : Catalogue S budget R) (U : ℕ) (a : Fin N → ℕ) : Factors N where
  f k := if k ∈ p.boxes then p.filt cat k else p.seed k (a k)
  r k := if k ∈ p.boxes then p.H k else a k
  group k := if k ∈ p.boxes then k else p.owner k (a k)
  limit k := if k ∈ p.boxes then p.H k * (cat.P (p.H k)).natDegree
    else if p.f k = 0 then a k else U
  divides := by
    intro k j nz
    split_ifs at * with h
    · exact (Wsupport nz).1
    · exact p.supportSeed k _ _ nz

def slots (Q : ℕ) (b : Bool) (s : Slots N) := p.boxesOn Q b ∪ s

theorem subsetOn (Q : ℕ) (b : Bool) (s : Slots N) (hs : s ⊆ p.seeds) :
    p.slots Q b s ⊆ p.boxes ∪ p.seeds :=
  union_subset_union (filter_subset _ _) hs

def layout (Q : ℕ) (t : Slots N) (ht : t ⊆ p.seeds) : Layout N B D where
  P := p.slots Q true t
  M := p.slots Q false (p.seeds \ t)
  dis := by
    apply disjoint_left.mpr
    intro k hk hm
    rcases mem_union.mp hk with a|a <;> rcases mem_union.mp hm with b|b
    · have h := (mem_filter.mp a).2
      have h' := (mem_filter.mp b).2
      exact (by decide : true ≠ false) (h.symm.trans h')
    · exact disjoint_left.mp p.dis (mem_filter.mp a).1 (mem_sdiff.mp b).1
    · exact disjoint_left.mp p.dis (mem_filter.mp b).1 (ht a)
    · exact (mem_sdiff.mp b).2 a
  d := p.d
  h := p.h
  dh := p.dh
  fresh := fun h => p.hd (union_subset (p.subsetOn Q true t ht)
    (p.subsetOn Q false _ sdiff_subset) h)
  off := fun h => p.hh (union_subset (p.subsetOn Q true t ht)
    (p.subsetOn Q false _ sdiff_subset) h)
  boxes := p.boxes
  num := p.nb
  copies := by
    apply le_trans _ p.ns
    apply card_le_card
    intro k hk
    obtain ⟨mem,no⟩ := mem_sdiff.mp hk
    exact (mem_union.mp (union_subset (p.subsetOn Q true t ht)
      (p.subsetOn Q false _ sdiff_subset) mem)).resolve_left no

theorem notBox {k : Fin N} (h : k ∈ p.seeds) : k ∉ p.boxes :=
  fun hb => disjoint_left.mp p.dis hb h

variable (cat : Catalogue S budget R) {Q U : ℕ} {a : Fin N → ℕ} {b : Bool} {s : Slots N}

theorem fit (height : ∀ j ∈ p.boxes, 0 < p.H j)
    (budgeted : ∑ k ∈ p.seeds, (p.order k+1) ≤ budget)
    (hs : s ⊆ p.seeds) (ok : ∀ k ∈ s, a k ∈ p.choices S Q U b k) :
    Fits cat (p.factors cat U a) (p.slots Q b s) U := by
  intro j
  let F := p.factors cat U a
  let A := (p.slots Q b s).filter fun k => F.group k = j
  have info (k) (hk : k ∈ A) (ne : k ≠ j) :
      k ∈ s ∧ p.owner k (a k) = j ∧ j ∈ p.boxesOn Q b ∧
        p.f k ≠ 0 ∧ p.f k * a k ∣ p.H j := by
    obtain ⟨mem,group⟩ := mem_filter.mp hk
    rcases mem_union.mp mem with box|seed
    · exact (ne (by simpa [F,factors,(mem_filter.mp box).1] using group)).elim
    have eq : p.owner k (a k) = j := by simpa [F,factors,p.notBox (hs seed)] using group
    have dif : p.owner k (a k) ≠ k := fun h => ne (h.symm.trans eq)
    obtain ⟨box,reg,dvd⟩ := (p.whereAt k (hs seed) (a k)).resolve_left dif
    have side := (mem_filter.mp (ok k seed)).2
    rw [eq] at box dvd
    refine ⟨seed,eq,mem_filter.mpr ⟨box,?_⟩,reg,dvd⟩
    simpa [positive,dif,eq,ne.symm] using side
  by_cases empty : A = ∅
  · exact Or.inr (Or.inr (Or.inl empty))
  obtain ⟨l,hl⟩ := nonempty_iff_ne_empty.mpr empty
  by_cases box : j ∈ p.boxes
  · have jmem : j ∈ A := by
      by_cases e : l = j
      · exact e ▸ hl
      exact mem_filter.mpr ⟨mem_union_left _ (info l hl e).2.2.1,by simp [F,factors,box]⟩
    have sub : A.erase j ⊆ p.seeds := by
      intro k hk
      exact hs (info k (mem_erase.mp hk).2 (mem_erase.mp hk).1).1
    refine Or.inr (Or.inl ⟨⟨j,jmem,?_,?_,p.f,p.order,fun k => p.psi k (a k),?_,?_,?_⟩⟩)
    · simpa [factors,box] using height j box
    · simp [factors,box,filt]
    · intro k hk
      obtain ⟨hm,_,_,reg,dvd⟩ := info k (mem_erase.mp hk).2 (mem_erase.mp hk).1
      have ap := (mem_filter.mp (mem_filter.mp (ok k hm)).1).2.1
      simp only [factors,p.notBox (hs hm),box,ite_false,ite_true]
      exact ⟨by simp [seed,reg],ap,dvd,p.periodicity k (hs hm) (a k)⟩
    · exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans budgeted
    · simp [factors,box]
  · have only (k) (hk : k ∈ A) : k = j := by
      by_contra ne
      exact box (mem_filter.mp (info k hk ne).2.2.1).1
    by_cases e : p.f j = 0
    · refine Or.inr (Or.inr (Or.inr ⟨j,?_,?_,?_⟩))
      · exact eq_singleton_iff_unique_mem.mpr ⟨by change j ∈ A; rw [← only l hl]; exact hl,only⟩
      · simpa [factors,box] using p.single j (a j) (e := e)
      · simp [factors,box,e]
    · exact Or.inl (by simp [factors,box,e])
end Plan
end
end I4Descenso
