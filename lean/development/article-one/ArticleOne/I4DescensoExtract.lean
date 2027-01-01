import ArticleOne.I4Descenso
import Mathlib.RingTheory.PowerSeries.Basic
namespace I4Descenso
open Finset PowerSeries
noncomputable section
abbrev PS := PowerSeries ℚ
variable {I : Type} [DecidableEq I]

theorem splitCoeff (a b : PS) (n : ℕ) (nz : coeff n (a*b) ≠ 0) :
    ∃ i j, i+j=n ∧ coeff i a ≠ 0 ∧ coeff j b ≠ 0 := by
  rw [coeff_mul] at nz
  obtain ⟨⟨i,j⟩,h,p⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨i,j,mem_antidiagonal.mp h,mul_ne_zero_iff.mp p⟩

theorem extract (s : Finset I) (f : I → PS) (n : ℕ)
    (nz : coeff n (∏ k ∈ s, f k) ≠ 0) :
    ∃ a : I → ℕ, ∑ k ∈ s, a k = n ∧ ∀ k ∈ s, coeff (a k) (f k) ≠ 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => exact ⟨fun _ => 0,by simp⟩
    | succ n => simp [coeff_one] at nz
  | @insert k s hk ih =>
    rw [prod_insert hk] at nz
    obtain ⟨i,j,rfl,h1,h2⟩ := splitCoeff _ _ _ nz
    obtain ⟨a,eq,nonzero⟩ := ih j h2
    refine ⟨fun l => if l = k then i else a l,?_,?_⟩
    · rw [sum_insert hk]
      simp only [ite_true]
      exact congrArg (i+·) ((sum_congr rfl fun l hl => by simp [ne_of_mem_of_not_mem hl hk]).trans eq)
    intro l hl
    rcases mem_insert.mp hl with rfl|hs
    · simpa using h1
    · simpa [ne_of_mem_of_not_mem hs hk] using nonzero l hs

/-- A fibre is one cleared box or a singleton exterior seed.
The degree bound applies to the collected product, before expanding it. -/
theorem grouped {J : Type} [DecidableEq J] [Fintype J] (s : Finset I)
    (f : I → PS) (group : I → J) (bound : J → ℕ) (n : ℕ)
    (deg : ∀ j d, d ≤ n → coeff d (∏ k ∈ s.filter (fun k => group k = j), f k) ≠ 0 → d ≤ bound j)
    (nz : coeff n (∏ k ∈ s, f k) ≠ 0) :
    ∃ a : I → ℕ, ∑ k ∈ s, a k = n ∧ ∀ k ∈ s,
      coeff (a k) (f k) ≠ 0 ∧ a k ≤ bound (group k) ∧ a k ≤ n := by
  let F := fun j => s.filter fun k => group k = j
  rw [← prod_fiberwise_of_maps_to (g := group) (t := univ) (fun _ _ => mem_univ _)] at nz
  obtain ⟨d,sumd,nd⟩ := extract _ _ _ nz
  choose a ha using fun j => extract (F j) f (d j) (nd j (mem_univ _))
  let v := fun k => a (group k) k
  have total : ∑ k ∈ s, v k = n := by
    rw [← sum_fiberwise_of_maps_to (g := group) (t := univ) (fun _ _ => mem_univ _),← sumd]
    refine sum_congr rfl fun j _ => Eq.trans ?_ (ha j).1
    exact sum_congr rfl fun k hk => by simp only [v,(mem_filter.mp hk).2]
  refine ⟨v,total,?_⟩
  intro k hk
  have h : k ∈ F (group k) := mem_filter.mpr ⟨hk,rfl⟩
  refine ⟨(ha _).2 k h,?_,(single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hk).trans_eq total⟩
  exact (single_le_sum (f := a (group k)) (fun _ _ => Nat.zero_le _) h).trans
    ((ha _).1.le.trans (deg _ _ ((single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans_eq sumd) (nd _ (mem_univ _))))
end
end I4Descenso
