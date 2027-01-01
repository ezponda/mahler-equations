import Lattices.Fractions

noncomputable section
namespace Lattice
open ArticleI ShortB
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def same (A B : Set ℕ) := ((A \ B) ∪ (B \ A)).Finite

/-- S contains the dilation primes and all finite within-class changes. -/
def Valid (S : Set ℕ) (I : ι → Set ℕ) (n : ι → ℕ) :=
  S.Finite ∧ Primes S ∧ (∀ i, supported S (n i)) ∧ ∀ i j, same (I i) (I j) →
    (I i \ I j) ∪ (I j \ I i) ⊆ S

theorem valid_exists (I : ι → Set ℕ) (n : ι → ℕ) (pr : ∀ i, Primes (I i))
    (pos : ∀ i, 0 < n i) : ∃ S, Valid S I n := by
  let A := ⋃ i, (↑(n i).primeFactors : Set ℕ)
  let d := fun i j => (I i \ I j) ∪ (I j \ I i)
  let B := ⋃ i, ⋃ j, ⋃ _ : (d i j).Finite, d i j
  have ha : A.Finite := Set.finite_iUnion fun i => (n i).primeFactors.finite_toSet
  have hb : B.Finite := Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    Set.finite_iUnion fun h => h
  refine ⟨A ∪ B,ha.union hb,?_,?_,?_⟩
  · intro p hp
    rcases hp with h|h
    · obtain ⟨i,t⟩ := Set.mem_iUnion.mp h
      exact (Nat.mem_primeFactors.mp t).1
    · obtain ⟨i,t⟩ := Set.mem_iUnion.mp h
      obtain ⟨j,t⟩ := Set.mem_iUnion.mp t
      obtain ⟨_,t⟩ := Set.mem_iUnion.mp t
      exact t.elim (fun g => pr i _ g.1) (fun g => pr j _ g.1)
  · intro i
    exact ⟨(pos i).ne',fun p hp e => Or.inl (Set.mem_iUnion.mpr
      ⟨i,Nat.mem_primeFactors.mpr ⟨hp,e,(pos i).ne'⟩⟩)⟩
  · intro i j h p hp
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨h,hp⟩⟩⟩)

abbrev Classes (S : Set ℕ) (I : ι → Set ℕ) := ↥(Set.range (fun i => I i \ S))
def tag (S : Set ℕ) (I : ι → Set ℕ) (i : ι) : Classes S I := ⟨_,i,rfl⟩

omit [Fintype ι] in
lemma tag_iff {S : Set ℕ} {I : ι → Set ℕ} {n : ι → ℕ} (ok : Valid S I n) (i j : ι) :
    tag S I i = tag S I j ↔ same (I i) (I j) := by
  rw [Subtype.ext_iff]
  change I i \ S = I j \ S ↔ _
  constructor
  · intro e
    apply ok.1.subset
    intro p hp
    have := Set.ext_iff.mp e p
    simp only [Set.mem_union,Set.mem_sdiff] at hp this
    tauto
  · intro h
    ext p
    have sub := @ok.2.2.2 i j h p
    simp only [Set.mem_union,Set.mem_sdiff] at sub ⊢
    tauto

def table (S : Set ℕ) (I : ι → Set ℕ) (n : ι → ℕ) := block K S I n (tag S I)

lemma table_iff {S : Set ℕ} {I : ι → Set ℕ} {n : ι → ℕ} (ok : Valid S I n)
    (pr : ∀ i, Primes (I i)) (c : ι → K) :
    (∑ i, c i • column K (I i) (n i)) = 0 ↔
    (∑ i, c i • table S I n i) = 0 := by
  let : Fintype (Classes S I) := (Set.finite_range _).fintype
  apply germ_iff I n _ Subtype.val ok.2.2.1 _ Subtype.val_injective _ (fun i => rfl)
  · rintro ⟨U,⟨j,rfl⟩⟩ p hp
    exact pr j p hp.1
  · rintro ⟨U,⟨j,rfl⟩⟩ p hp
    exact hp.2

def rank {M : Type} [AddCommGroup M] [Module K M] (V : ι → M) :=
  Module.finrank K (Submodule.span K (Set.range V))

def classSum (S : Set ℕ) (I : ι → Set ℕ) (n : ι → ℕ) :=
  let : Fintype (Classes S I) := (Set.finite_range _).fintype
  ∑ j : Classes S I, rank (fun i : {i // tag S I i = j} => frac K S (I i.val) (n i.val))

/-- The direct sum dimension, with one basis chosen in each fibre. -/
theorem sum_rank (t : ι → κ) (v : ι → ℕ → K) :
    rank (fun i j => if t i = j then v i else 0) =
    ∑ j : κ, rank (fun i : {i // t i = j} => v i.val) := by
  let V := fun i j => if t i = j then v i else 0
  let W := fun j (i : {i // t i = j}) => v i.val
  choose D a inj span li using fun j => exists_linearIndependent' K (W j)
  let : ∀ j, Fintype (D j) := fun j => Fintype.ofInjective _ (inj j)
  let A := fun i : Σ j, D j => (a i.1 i.2).val
  have hit (j : κ) (l : D j) : t (A ⟨j,l⟩) = j := (a j l).property
  have free : LinearIndependent K (V ∘ A) := by
    rw [Fintype.linearIndependent_iff]
    intro c h
    rintro ⟨j,l⟩
    apply Fintype.linearIndependent_iff.mp (li j) (fun k => c ⟨j,k⟩) _ l
    have e := congrFun h j
    rw [Fintype.sum_sigma] at e
    simp only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,V,hit,smul_ite,
      smul_zero,Pi.zero_apply] at e
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at e
    · simpa only [A,W,Function.comp_apply,↓reduceIte] using e
    · intro k _ hne
      simp [hne]
  have total : Submodule.span K (Set.range (V ∘ A)) = Submodule.span K (Set.range V) := by
    apply le_antisymm (Submodule.span_mono (Set.range_comp_subset_range A V))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem : v i ∈ Submodule.span K (Set.range (W (t i) ∘ a (t i))) := by
      rw [span]
      exact Submodule.subset_span ⟨⟨i,rfl⟩,rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
    have e : V i = ∑ l, c l • V (A ⟨t i,l⟩) := by
      funext j
      simp only [V,Finset.sum_apply,Pi.smul_apply,hit]
      by_cases eq : t i = j
      · simp only [eq,↓reduceIte]
        exact hc.symm
      · simp [eq]
    rw [e]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨t i,l⟩,rfl⟩))
  change rank V = ∑ j, rank (W j)
  unfold rank
  rw [← total,finrank_span_eq_card free,Fintype.card_sigma]
  exact Finset.sum_congr rfl fun j _ => by rw [← span j,finrank_span_eq_card (li j)]

theorem rank_table (S : Set ℕ) (I : ι → Set ℕ) (n : ι → ℕ) :
    rank (table S I n) = classSum S I n := by
  let : Fintype (Classes S I) := (Set.finite_range _).fintype
  exact sum_rank (tag S I) (fun i => frac K S (I i) (n i))
end Lattice
