import Exact.OneDescent

/-! Positive integral weights separating all local monomials in a box.
Only the weight, rather than both weight and total degree, is needed
to bound the final exponents in the one-descent argument. -/
noncomputable section
namespace ArticleI
open Finset
open scoped Classical
variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem restrictedWeights (s : Finset X) (d : ℕ) :
    ∃ w : X → ℕ, (∀ i, 0 < w i) ∧ ∀ u v : X → ℕ, (∀ i, u i ≤ d) → (∀ i, v i ≤ d) →
      (∑ i ∈ s, w i*u i) = (∑ i ∈ s, w i*v i) → ∀ i ∈ s, u i = v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨w,pos,e⟩ := ih
    let B := (∑ i ∈ s, w i*d)+1
    let t (i) := if i = j then B else w i
    have split (u : X → ℕ) :
        (∑ i ∈ insert j s, t i*u i) = B*u j + ∑ i ∈ s, w i*u i := by
      rw [sum_insert hj,show t j = B from if_pos rfl]
      congr 1
      exact sum_congr rfl fun i hi => by rw [show t i = w i from if_neg (by rintro rfl;contradiction)]
    have lt (u : X → ℕ) (h : ∀ i, u i ≤ d) : (∑ i ∈ s, w i*u i) < B :=
      Nat.lt_succ_of_le (sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (h i)))
    refine ⟨t,fun i => by unfold t;split;exact Nat.succ_pos _;exact pos i,?_⟩
    intro u v hu hv eq
    rw [split,split] at eq
    have f : u j = v j := by
      rcases lt_trichotomy (u j) (v j) with a|a|a
      · have b := Nat.mul_le_mul_left B (show u j+1 ≤ v j from a)
        have := lt u hu
        rw [Nat.mul_succ] at b
        omega
      · exact a
      · have b := Nat.mul_le_mul_left B (show v j+1 ≤ u j from a)
        have := lt v hv
        rw [Nat.mul_succ] at b
        omega
    rw [f] at eq
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · exact f
    · exact e u v hu hv (Nat.add_left_cancel eq) i a

theorem privateWeights (X : Type) [Fintype X] (d : ℕ) :
    ∃ (W : ℕ) (w : X → ℕ), (∀ i, 0 < w i) ∧ (∀ i, w i ≤ W) ∧
      ∀ u v : X → ℕ, (∀ i, u i ≤ d) → (∀ i, v i ≤ d) → mass w u = mass w v → u = v := by
  obtain ⟨w,p,h⟩ := restrictedWeights (univ : Finset X) d
  exact ⟨univ.sup w,w,p,fun i => le_sup (mem_univ i),
    fun u v hu hv eq => funext (fun i => h u v hu hv eq i (mem_univ i))⟩

theorem massPos {w v : X → ℕ} (p : ∀ i, 0 < w i) (nz : v ≠ 0) : 0 < mass w v := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp nz
  exact lt_of_lt_of_le (Nat.mul_pos (p i) (Nat.pos_of_ne_zero e))
    (single_le_sum (f:=fun i => w i*v i) (fun _ _ => Nat.zero_le _) (mem_univ i))
end ArticleI
