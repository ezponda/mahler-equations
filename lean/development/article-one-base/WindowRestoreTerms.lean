import WindowRestoreTags
import WindowFilterNormalization

/-! Restore an actual capped term from the local slot choices. The
only possible interior occurrences are on rays, and their total
degree fits each small box. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} {g : X ⊕ Y → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (s : SlotSpec I π positions) [Fintype I]

def ActualWord (data : ∀ p : Outer e m N, CappedOuter e p positions small H P) (n : ℕ) :=
  Σ p : Outer e m N, {_a : OriginalIndices (data p) n // ∀ i, scalarAt e p i ≠ 0}

def ActualWord.weight
    {data : ∀ p : Outer e m N, CappedOuter e p positions small H P} {n : ℕ}
    (a : ActualWord data n) : K :=
  (∏ i : copies m, scalarAt e a.1 i) * a.2.val.weight (data a.1)

variable {h : ℕ}
variable (a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h)
variable (d : CappedOuter e (a.tags s) positions small H P)

omit [Fintype I] in
theorem RestoredWord.mixedOutside (j : I) : mixedLabel m (a.1.1 j) ∉ d.inside := by
  intro hi
  obtain ⟨reg,k,hk,div⟩ := (d.read _).mp hi
  rw [a.seedSeries_mixed s] at reg div
  rw [a.seedDilation_mixed s] at div
  exact (a.1.2 j).property.exterior ((a.1.2 j).property.typeOf.mpr reg) k hk div

theorem RestoredWord.rayInside
    (cover : ∀ j : RayCopy m, copySeed (rayLabel m j) (a.2.val j).1 ≠ .impulse →
      ∃ k ∈ positions ∩ small,
        (copySeed (rayLabel m j) (a.2.val j).1).conductor *
          copyDilation (rayLabel m j) (a.2.val j).1 ∣ H k)
    (i : d.inside) : d.cover i ∈ small := by
  generalize he : (splitCopies m).symm i.val = v
  have eq := (splitCopies m).apply_symm_apply i.val
  rw [he] at eq
  cases v with
  | inl j =>
    have this : mixedLabel m (a.1.1 (a.1.1.symm j)) = i.val := by simpa [splitCopies] using eq
    exact ((a.mixedOutside s d (a.1.1.symm j)) (this ▸ i.property)).elim
  | inr j =>
    change rayLabel m j = i.val at eq
    have reg := ((d.read i.val).mp i.property).1
    rw [← eq,a.seedSeries_ray s] at reg
    obtain ⟨k,hk,hdiv⟩ := cover j reg
    apply d.prefer i
    refine ⟨k,hk,?_⟩
    rw [← eq,a.seedSeries_ray s,a.seedDilation_ray s]
    exact hdiv

theorem RestoredWord.rayDegree_le (k : positions) :
    (∑ i : d.inside with d.cover i = k.val, a.seedIndex s i.val *
      dilateAt e (a.tags s) i.val) ≤ h := by
  let f (i : copies m) := a.seedIndex s i * dilateAt e (a.tags s) i
  let emb : RayCopy m ↪ copies m := ⟨rayLabel m,fun j k eq =>
    Sum.inr_injective ((splitCopies m).injective eq)⟩
  let S := (univ.filter fun i : d.inside => d.cover i = k.val).map
    (⟨Subtype.val,Subtype.val_injective⟩ : d.inside ↪ copies m)
  let T := (univ : Finset (RayCopy m)).map emb
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    generalize he : (splitCopies m).symm j.val = v
    have eq := (splitCopies m).apply_symm_apply j.val
    rw [he] at eq
    cases v with
    | inl l =>
      have this : mixedLabel m (a.1.1 (a.1.1.symm l)) = j.val := by simpa [splitCopies] using eq
      exact ((a.mixedOutside s d (a.1.1.symm l)) (this ▸ j.property)).elim
    | inr l => exact mem_map.mpr ⟨l,mem_univ _,eq⟩
  have hs : (∑ i ∈ S, f i) ≤ ∑ i ∈ T, f i :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  unfold S T at hs
  rw [sum_map,sum_map] at hs
  refine hs.trans_eq ?_
  change (∑ j : RayCopy m, a.seedIndex s (rayLabel m j) *
    dilateAt e (a.tags s) (rayLabel m j)) = h
  simp_rw [a.seedIndex_ray s,a.seedDilation_ray s]
  exact a.2.property.degree

theorem RestoredWord.cap
    (separate : ∀ j k (q : positions), s.near j q → s.near k q → j = k)
    (nearSmall : ∀ j k, s.near j k → k.val ∉ small)
    (size : ∀ k : positions, h ≤ H k.val*((P k.val).natDegree))
    (cover : ∀ j : RayCopy m, copySeed (rayLabel m j) (a.2.val j).1 ≠ .impulse →
      ∃ k ∈ positions ∩ small,
        (copySeed (rayLabel m j) (a.2.val j).1).conductor *
          copyDilation (rayLabel m j) (a.2.val j).1 ∣ H k) :
    ∀ k : positions, a.filterIndex s k * H k.val + (∑ i : d.inside with d.cover i = k.val,
      a.seedIndex s i.val * dilateAt e (a.tags s) i.val) ≤ H k.val*(P k.val).natDegree := by
  intro k
  by_cases sk : k.val ∈ small
  · rw [a.filterIndex_off s k (fun j hj => nearSmall j k hj sk),zero_mul,zero_add]
    exact (a.rayDegree_le s d k).trans (size k)
  · have empty : (univ.filter fun i : d.inside => d.cover i = k.val) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact sk ((mem_filter.mp hi).2 ▸ a.rayInside s d cover i)
    rw [empty,sum_empty,add_zero]
    by_cases has : ∃ j, s.near j k
    · obtain ⟨j,hj⟩ := has
      rw [a.filterIndex_on s j k hj separate,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ ((a.1.2 j).val.2.2 k).isLt)
    · rw [a.filterIndex_off s k (fun j hj => has ⟨j,hj⟩),zero_mul]
      exact Nat.zero_le _

def RestoredWord.restore
    (data : ∀ p : Outer e m N, CappedOuter e p positions small H P)
    (separate : ∀ j k (q : positions), s.near j q → s.near k q → j = k)
    (nearSmall : ∀ j k, s.near j k → k.val ∉ small)
    (size : ∀ k : positions, h ≤ H k.val*((P k.val).natDegree))
    (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0)
    (cover : ∀ j : RayCopy m, copySeed (rayLabel m j) (a.2.val j).1 ≠ .impulse →
      ∃ k ∈ positions ∩ small,
        (copySeed (rayLabel m j) (a.2.val j).1).conductor *
          copyDilation (rayLabel m j) (a.2.val j).1 ∣ H k) :
    ActualWord data ((∑ j, s.target j) + h) := by
  have seed (i : copies m) :
      PowerSeries.coeff (a.seedIndex s i) (seedAt e (a.tags s) i).series ≠ 0 := by
    obtain ⟨i,rfl⟩ := (splitCopies m).surjective i
    rcases i with j|j
    · have eq : splitCopies m (.inl j) = mixedLabel m (a.1.1 (a.1.1.symm j)) := by
        simp [splitCopies]
      rw [eq,a.seedIndex_mixed s,a.seedSeries_mixed s]
      exact (a.1.2 (a.1.1.symm j)).property.seed
    · change PowerSeries.coeff (a.seedIndex s (rayLabel m j))
        (seedAt e (a.tags s) (rayLabel m j)).series ≠ 0
      rw [a.seedIndex_ray s,a.seedSeries_ray s]
      exact a.2.property.seed j
  have filter (k : positions) : (P k.val).coeff (a.filterIndex s k) ≠ 0 := by
    by_cases has : ∃ j, s.near j k
    · obtain ⟨j,hj⟩ := has
      rw [a.filterIndex_on s j k hj separate]
      exact (a.1.2 j).property.filter k
    · rw [a.filterIndex_off s k (fun j hj => has ⟨j,hj⟩)]
      exact constant k.val k.property
  have scalar (i : copies m) : scalarAt e (a.tags s) i ≠ 0 := by
    unfold scalarAt
    obtain ⟨i,rfl⟩ := (splitCopies m).surjective i
    rcases i with j|j
    · have eq : splitCopies m (.inl j) = mixedLabel m (a.1.1 (a.1.1.symm j)) := by
        simp [splitCopies]
      rw [eq,a.tag_mixed s]
      exact (a.1.2 (a.1.1.symm j)).property.scalar
    · change (e (.inr j.1)).scalar (chooseTag e (a.tags s) (rayLabel m j)) ≠ 0
      rw [a.tag_ray s]
      exact a.2.property.scalar j
  refine ⟨a.tags s,⟨⟨a.seedIndex s,a.filterIndex s,a.degree s,?_,filter,seed⟩,scalar⟩⟩
  exact a.cap s (data (a.tags s)) separate nearSmall size cover

end ArticleI.Manuscript.WindowRawArrays
