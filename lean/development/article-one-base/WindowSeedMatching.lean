import WindowLabelMatching
import WindowSeedFibres

/-! Classification of the copies assigned to the specified target slots. -/
noncomputable section
namespace ArticleI.Manuscript.WindowDegrees
open scoped Classical
open Finset
variable {J M H Y : Type} [Fintype J] [Fintype M] [Fintype H] [Fintype Y]

/-- At the target slots whose multipliers pass the sieve, a small seed
index is excluded. The maximal regular mixed degree then accounts
for exactly the regular copies, leaving impulses in the other slots. -/
theorem Match.seedClassification {w : WindowDegrees J M H Y} (pairing : w.Match)
    (regularSlots : Finset J) (label : M → IntegralSeedLabel)
    (t s : M → ℕ) (degree : ∀ m, w.mixed m = t m*s m) (tpos : ∀ m, 0 < t m)
    (interior : M → Prop) (B : ℕ)
    (low : ∀ m, label m = .impulse ∨ interior m → t m ≤ B)
    (sieve : ∀ j ∈ regularSlots, ∀ m, ∀ U : Finset H, (∀ a ∈ U, 0 < w.shift a) →
      1 ≤ t m → t m ≤ B → w.target j ≠ (∑ a ∈ U, w.shift a)+t m*s m)
    (top : (univ.filter fun m => label m ≠ .impulse).card ≤ regularSlots.card) :
    (∀ j ∈ regularSlots, label (pairing.copy j) ≠ .impulse ∧ ¬ interior (pairing.copy j)) ∧
    ∀ j ∉ regularSlots, label (pairing.copy j) = .impulse := by
  have high (j : J) (hj : j ∈ regularSlots) : B < t (pairing.copy j) := by
    by_contra! h
    apply sieve j hj (pairing.copy j) (pairing.used j) (pairing.activeShift j) (tpos _) h
    rw [pairing.block,degree,add_comm]
  have regular (j : J) (hj : j ∈ regularSlots) :
      label (pairing.copy j) ≠ .impulse ∧ ¬ interior (pairing.copy j) :=
    ⟨fun h => (high j hj).not_ge (low _ (Or.inl h)),
      fun h => (high j hj).not_ge (low _ (Or.inr h))⟩
  let R : Finset M := univ.filter fun m => label m ≠ .impulse
  have sub : regularSlots.map pairing.copy.toEmbedding ⊆ R := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hm
    exact mem_filter.mpr ⟨mem_univ _,(regular j hj).1⟩
  have equal : regularSlots.map pairing.copy.toEmbedding = R :=
    eq_of_subset_of_card_le sub (by rw [card_map]; exact top)
  refine ⟨regular,fun j hj => ?_⟩
  by_contra no
  have memb : pairing.copy j ∈ R := mem_filter.mpr ⟨mem_univ _,no⟩
  rw [← equal] at memb
  obtain ⟨i,hi,eq⟩ := mem_map.mp memb
  exact hj (pairing.copy.injective eq ▸ hi)

omit [Fintype M] in
/-- Once all shifts in a target block are assigned to some target,
the residual ray indices occupy exactly the nonnegative offset.
If the box step exceeds the window radius, the inequality itself
forces all unused degrees to be zero. -/
theorem Match.windowResidual {w : WindowDegrees J M H Y} (pairing : w.Match)
    (width : ℕ) (cap : w.offset ≤ (width : ℤ))
    (large : ∀ a, 0 < w.shift a → width < w.shift a) :
    0 ≤ w.offset ∧ (∀ a, (∀ i, a ∉ pairing.used i) → w.shift a = 0) ∧
      w.offset = ((∑ y, w.ray y) : ℕ) := by
  have off : 0 ≤ w.offset := by rw [pairing.remainder]; positivity
  have noUnused (a : H) (ha : a ∉ univ.biUnion pairing.used) : w.shift a = 0 := by
    by_contra nz
    have mem : a ∈ (univ : Finset H) \ univ.biUnion pairing.used :=
      mem_sdiff.mpr ⟨mem_univ _,ha⟩
    have le : w.shift a ≤ ∑ j ∈ (univ : Finset H) \ univ.biUnion pairing.used, w.shift j :=
      single_le_sum (fun _ _ => Nat.zero_le _) mem
    have r := pairing.remainder
    have h := large a (Nat.pos_of_ne_zero nz)
    omega
  have zero : ∑ a ∈ (univ : Finset H) \ univ.biUnion pairing.used, w.shift a = 0 :=
    sum_eq_zero (fun a ha => noUnused a (mem_sdiff.mp ha).2)
  have noUnusedAt (a : H) (ha : ∀ i, a ∉ pairing.used i) : w.shift a = 0 := by
    apply noUnused a
    simp [ha]
  exact ⟨off,noUnusedAt,by simpa only [zero,Nat.cast_zero,add_zero] using pairing.remainder⟩

end ArticleI.Manuscript.WindowDegrees
