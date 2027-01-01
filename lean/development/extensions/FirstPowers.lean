import Mathlib

/-!
# First powers and triangular relations

The linear step in Article I, grids, "The first N powers". A relation
on the surviving labels extends by zero to the full list. Its expansion
in the given rows cannot have a last nonzero coefficient, since the
corresponding terminal coordinate was deleted. Only containment of the
kernel in the row span is needed for independence.
-/

set_option autoImplicit false

namespace BetaI.FirstPowers

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Delete the terminal labels of a family of rows in increasing pivot order.
The kernel hypothesis is written coordinatewise on the finite list. -/
theorem triangular (s t : Finset ℕ) (p : ℕ → ℕ) (v : ℕ → V) (r : ℕ → ℕ → K)
    (hp : StrictMono p) (hsub : t.image p ⊆ s)
    (hdiag : ∀ k ∈ t, r k (p k) ≠ 0)
    (htail : ∀ k ∈ t, ∀ n ∈ s, p k < n → r k n = 0)
    (hker : ∀ c : ℕ → K, (∑ n ∈ s, c n • v n) = 0 →
      ∃ a : ℕ → K, ∀ n ∈ s, c n = ∑ k ∈ t, a k * r k n) :
    LinearIndependent K (fun n : ↥(s \ t.image p) => v n.val) := by
  classical
  let u := s \ t.image p
  rw [Fintype.linearIndependent_iff]
  intro b hb
  let c : ℕ → K := fun n => if h : n ∈ u then b ⟨n, h⟩ else 0
  have hc : (∑ n ∈ s, c n • v n) = 0 := by
    calc
      _ = ∑ n ∈ u, c n • v n := by
        symm
        apply sum_subset (show u ⊆ s from fun _ h => (mem_sdiff.mp h).1)
        intro n _ hn
        simp [c, hn]
      _ = ∑ n ∈ u.attach, c n.val • v n.val :=
        (sum_attach u (fun n => c n • v n)).symm
      _ = 0 := by
        change (∑ n : ↥u, c n.val • v n.val) = 0
        refine Eq.trans ?_ (show (∑ n : ↥u, b n • v n.val) = 0 from hb)
        apply sum_congr rfl
        intro n _
        simp only [c, dite_eq_left n.property]
        rfl
  obtain ⟨a, ha⟩ := hker c hc
  have hz : ∀ k ∈ t, a k = 0 := by
    intro i hi
    by_contra hne
    let A := t.filter (fun k => a k ≠ 0)
    have hA : A.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
    let k := A.max' hA
    have hk : k ∈ A := A.max'_mem hA
    obtain ⟨hkt, hak⟩ := mem_filter.mp hk
    have him : p k ∈ t.image p := mem_image_of_mem p hkt
    have hout : p k ∉ u := fun h => (mem_sdiff.mp h).2 him
    have he := ha (p k) (hsub him)
    have hzero : c (p k) = 0 := by simp [c, hout]
    rw [hzero, sum_eq_single_of_mem k hkt] at he
    · exact (mul_ne_zero hak (hdiag k hkt)) he.symm
    · intro j hj hjk
      by_cases haj : a j = 0
      · rw [haj, zero_mul]
      have hle : j ≤ k := le_max' A j (mem_filter.mpr ⟨hj, haj⟩)
      rw [htail j hj (p k) (hsub him) (hp (lt_of_le_of_ne hle hjk)), mul_zero]
  intro n
  have hn : n.val ∈ u := n.property
  have he := ha n.val (mem_sdiff.mp hn).1
  have hc0 : c n.val = 0 := by
    rw [he]
    apply sum_eq_zero
    intro k hk
    rw [hz k hk, zero_mul]
  simpa only [c, dite_eq_left hn] using hc0

/-- Labels left after deleting the pivots D, 2D, ... up to N. -/
def kept (N D : ℕ) : Finset ℕ :=
  Icc 1 N \ (Icc 1 (N / D)).image (fun k => D * k)

private theorem pivots_subset (N D : ℕ) (hD : 0 < D) :
    (Icc 1 (N / D)).image (fun k => D * k) ⊆ Icc 1 N := by
  intro n hn
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  exact mem_Icc.mpr ⟨Nat.mul_pos hD hk₁, by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hD).mp hk₂⟩

/-- The survivor criterion in numerical labels. -/
theorem mem_kept {N D n : ℕ} (hD : 0 < D) :
    n ∈ kept N D ↔ 1 ≤ n ∧ n ≤ N ∧ ¬ D ∣ n := by
  rw [kept, mem_sdiff, mem_Icc]
  constructor
  · rintro ⟨⟨hn, hnN⟩, hout⟩
    refine ⟨hn, hnN, ?_⟩
    rintro ⟨k, rfl⟩
    apply hout
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra! h
      have hk : k = 0 := by omega
      simp [hk] at hn
    · exact (Nat.le_div_iff_mul_le hD).mpr (by rwa [Nat.mul_comm])
  · rintro ⟨hn, hnN, hnd⟩
    refine ⟨⟨hn, hnN⟩, ?_⟩
    intro him
    obtain ⟨k, _, he⟩ := mem_image.mp him
    exact hnd ⟨k, he.symm⟩

/-- Count the remaining labels, including the empty cases N = 0 or D = 1. -/
theorem card_kept (N D : ℕ) (hD : 0 < D) :
    (kept N D).card = N - N / D := by
  have hp : StrictMono (fun k : ℕ => D * k) :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_left h hD
  rw [kept, card_sdiff_of_subset (pivots_subset N D hD),
    card_image_of_injective _ hp.injective, Nat.card_Icc, Nat.card_Icc]
  generalize N / D = q
  omega

/-- Independence and cardinality for the first N powers, conditional on
the row description of relations. The passage to transcendence degree
requires the affine ideal theorem separately. -/
theorem firstPowers (N D : ℕ) (hD : 0 < D) (v : ℕ → V) (r : ℕ → ℕ → K)
    (hdiag : ∀ k ∈ Icc 1 (N / D), r k (D * k) ≠ 0)
    (htail : ∀ k ∈ Icc 1 (N / D), ∀ n ∈ Icc 1 N, D * k < n → r k n = 0)
    (hker : ∀ c : ℕ → K, (∑ n ∈ Icc 1 N, c n • v n) = 0 →
      ∃ a : ℕ → K, ∀ n ∈ Icc 1 N, c n = ∑ k ∈ Icc 1 (N / D), a k * r k n) :
    LinearIndependent K (fun n : ↥(kept N D) => v n.val) ∧
      (kept N D).card = N - N / D := by
  exact ⟨triangular (Icc 1 N) (Icc 1 (N / D)) (fun k => D * k) v r
    (fun _ _ h => Nat.mul_lt_mul_of_pos_left h hD)
    (pivots_subset N D hD) hdiag htail hker, card_kept N D hD⟩

end BetaI.FirstPowers
