import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite counts for the two exclusions in the choice of window multipliers. -/
namespace ArticleI.Manuscript
open Finset

/-- Two multipliers in the same congruence exclusion agree modulo the
dilation with its common factor removed. -/
theorem excludedMultipliersCongruent {s Q A u v : ℕ} (hs : 0 < s)
    (hu : u*Q ≡ A [MOD s]) (hv : v*Q ≡ A [MOD s]) :
    u ≡ v [MOD s / s.gcd Q] :=
  (hu.trans hv.symm).cancel_right_div_gcd hs

/-- A residue class fits at most one point in each quotient cell. Measuring
cells from the lower endpoint keeps the bound uniform in its location. -/
theorem congruenceExclusionCard (s Q A lo hi : ℕ) (hs : 0 < s) :
    ((Icc lo hi).filter (fun u => u*Q ≡ A [MOD s])).card ≤
      (hi-lo)/(s/s.gcd Q)+1 := by
  let m := s/s.gcd Q
  apply le_trans (b := (range ((hi-lo)/m+1)).card)
  · apply card_le_card_of_injOn (fun u => (u-lo)/m)
    · intro u hu
      have uhi := (mem_Icc.mp (mem_filter.mp hu).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right uhi _)))
    · intro u hu v hv eq
      obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
      obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
      have cs : u ≡ v [MOD m] := excludedMultipliersCongruent hs hu₂ hv₂
      have hulo := (mem_Icc.mp hu₁).1
      have hvlo := (mem_Icc.mp hv₁).1
      have d : u-lo ≡ v-lo [MOD m] := Nat.ModEq.sub hulo hvlo cs (Nat.ModEq.refl lo)
      change (u-lo)/m = (v-lo)/m at eq
      have total := Nat.mod_add_div (u-lo) m
      rw [show (u-lo)%m = (v-lo)%m from d, eq, Nat.mod_add_div] at total
      omega
  · rw [card_range]

/-- The excluded candidates for one shift and one dilation. -/
noncomputable def smallSeedExcluded (s Q A B : ℕ) (U : Finset ℕ) : Finset ℕ :=
  @Finset.filter _ (fun u => ∃ t ∈ Icc 1 B, u*Q = A+t*s) (fun _ => Classical.propDecidable _) U

theorem mem_smallSeedExcluded {s Q A B u : ℕ} {U : Finset ℕ} :
    u ∈ smallSeedExcluded s Q A B U ↔ u ∈ U ∧ ∃ t ∈ Icc 1 B, u*Q = A+t*s := by
  unfold smallSeedExcluded
  exact @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

/-- For fixed shift and dilation the exact equality excludes at most as
many multipliers as there are permitted seed degrees. -/
theorem smallSeedExclusionCard (s Q A B : ℕ) (hQ : 0 < Q) (U : Finset ℕ) :
    (smallSeedExcluded s Q A B U).card ≤ B := by
  let E := smallSeedExcluded s Q A B U
  have ex (u : E) := (mem_smallSeedExcluded.mp u.property).2
  choose t ht h using ex
  have inj : Function.Injective (fun u : E => (⟨t u,ht u⟩ : ↥(Icc 1 B))) := by
    intro x y he
    have e := congrArg Subtype.val he
    change t x = t y at e
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_right hQ
    rw [h x,h y,e]
  have c := Fintype.card_le_of_injective _ inj
  simpa [E] using c

/-- The two exclusion counts give a simultaneous surviving multiplier in any
specified finite set of eligible candidates. The input compares cardinalities
at a single scale and is independent of the chosen multiplier. -/
theorem selectWindowMultiplier (Q B R lo hi : ℕ) (hQ : 0 < Q)
    (pairs : Finset (ℕ × ℕ)) (U : Finset ℕ) (inInterval : U ⊆ Icc lo hi)
    (positive : ∀ a ∈ pairs, 0 < a.2) (hR : 0 < R)
    (enough : pairs.card * (B + ((hi-lo)/R+1)) < U.card) :
    ∃ u ∈ U, ∀ a ∈ pairs,
      (∀ t ∈ Icc 1 B, u*Q ≠ a.1+t*a.2) ∧
      (R ≤ a.2/a.2.gcd Q → ¬ u*Q ≡ a.1 [MOD a.2]) := by
  let small (a : ℕ × ℕ) := smallSeedExcluded a.2 Q a.1 B U
  let large (a : ℕ × ℕ) := U.filter fun u =>
    R ≤ a.2/a.2.gcd Q ∧ u*Q ≡ a.1 [MOD a.2]
  let bad := pairs.biUnion fun a => small a ∪ large a
  have large_le (a : ℕ × ℕ) (ha : a ∈ pairs) : (large a).card ≤ (hi-lo)/R+1 := by
    by_cases hr : R ≤ a.2/a.2.gcd Q
    · have sub : large a ⊆ (Icc lo hi).filter (fun u => u*Q ≡ a.1 [MOD a.2]) := by
        intro u hu
        rw [mem_filter] at hu ⊢
        exact ⟨inInterval hu.1,hu.2.2⟩
      exact (card_le_card sub).trans
        ((congruenceExclusionCard a.2 Q a.1 lo hi (positive a ha)).trans
          (Nat.add_le_add_right (Nat.div_le_div_left hr hR) 1))
    · simp [large,hr]
  have bd : bad.card ≤ pairs.card * (B + ((hi-lo)/R+1)) := by
    apply card_biUnion_le_card_mul
    intro a ha
    exact (card_union_le _ _).trans
      (Nat.add_le_add (smallSeedExclusionCard a.2 Q a.1 B hQ U) (large_le a ha))
  have witness : ¬ U ⊆ bad := fun h => (Nat.not_lt_of_ge (card_le_card h)) (bd.trans_lt enough)
  obtain ⟨u,hu,good⟩ := not_subset.mp witness
  refine ⟨u,hu,fun a ha => ⟨?_,?_⟩⟩
  · intro t ht eq
    exact good (mem_biUnion.mpr ⟨a,ha,mem_union_left _ (mem_smallSeedExcluded.mpr ⟨hu,t,ht,eq⟩)⟩)
  · intro hr eq
    exact good (mem_biUnion.mpr ⟨a,ha,mem_union_right _ (mem_filter.mpr ⟨hu,hr,eq⟩)⟩)

/-- A fixed progression supplies a prescribed number of candidates in
any interval wide enough to pay for rounding its endpoints. -/
theorem progressionCard (m r lo hi n : ℕ) (hm : 0 < m)
    (wide : lo + m*(n+2) ≤ hi) :
    n ≤ ((Icc lo hi).filter (fun u => u ≡ r [MOD m])).card := by
  let start := r%m + m*(lo/m+1)
  have rem := Nat.mod_add_div lo m
  have remLo := Nat.mod_lt lo hm
  have remR := Nat.mod_lt r hm
  have low : lo ≤ start := by
    unfold start
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have upper : start ≤ lo+2*m := by
    unfold start
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have bd : (range n).card ≤ ((Icc lo hi).filter (fun u => u ≡ r [MOD m])).card := by
    apply card_le_card_of_injOn (fun i => start + m*i)
    · intro i hi'
      have hi' := mem_range.mp hi'
      have grow := Nat.mul_le_mul_left m hi'.le
      change start + m*i ∈ (Icc lo hi).filter (fun u => u ≡ r [MOD m])
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,?_⟩
      · rw [Nat.mul_add, Nat.mul_comm m 2] at wide
        omega
      · change (r%m + m*(lo/m+1) + m*i) % m = r%m
        simp [Nat.add_mod]
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel eq)
  simpa using bd

/-- Choose a surviving point of the requested progression in each cell.
Applications use a common scale and disjoint separated intervals. -/
theorem selectWindowProgressions {ι : Type} (Q B R m : ℕ)
    (hQ : 0 < Q) (hR : 0 < R) (hm : 0 < m)
    (pairs : Finset (ℕ × ℕ)) (lo hi r : ι → ℕ)
    (positive : ∀ a ∈ pairs, 0 < a.2)
    (wide : ∀ j, lo j + m*(pairs.card*(B+((hi j-lo j)/R+1))+3) ≤ hi j) :
    ∃ u : ι → ℕ, ∀ j, u j ∈ Icc (lo j) (hi j) ∧ u j ≡ r j [MOD m] ∧
      ∀ a ∈ pairs, (∀ t ∈ Icc 1 B, u j*Q ≠ a.1+t*a.2) ∧
        (R ≤ a.2/a.2.gcd Q → ¬ u j*Q ≡ a.1 [MOD a.2]) := by
  have ex (j : ι) := selectWindowMultiplier Q B R (lo j) (hi j) hQ pairs
    ((Icc (lo j) (hi j)).filter (fun u => u ≡ r j [MOD m])) (filter_subset _ _)
    positive hR (progressionCard m (r j) (lo j) (hi j) _ hm (wide j))
  choose u hu h using ex
  exact ⟨u,fun j => ⟨(mem_filter.mp (hu j)).1,(mem_filter.mp (hu j)).2,h j⟩⟩

end ArticleI.Manuscript
