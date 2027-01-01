import Exact.SectionsBound

/-! The loss in a residue step is absorbed by subtracting the fixed
degree allowance from the induction parameter. -/
noncomputable section
namespace ArticleI
open PowerSeries Submodule Finset
open scoped Classical
variable {L : Set Series} {p b h : ℕ} {u : Series}

theorem shiftLift (D : Polynomial K) (step : ∀ x ∈ L, (D:Series)*x ∈ shifts b (V p '' L))
    (hu : u ∈ shifts h L) : (D:Series)*u ∈ shifts (h+b) (V p '' L) := by
  induction hu using span_induction with
  | mem v hv =>
    obtain ⟨i,hi,t,ht,rfl⟩ := hv
    rw [mul_left_comm]
    exact shiftScale hi (step t ht)
  | zero => simp
  | add v w _ _ a c => rw [mul_add];exact add_mem a c
  | smul a v _ e => rw [mul_smul_comm];exact smul_mem _ a e

theorem shrinkHeight (hp : 2 ≤ p) (e : b+p < h) :
    (h+b)/p < h ∧ p*max ((h+b)/p-b) 1 ≤ max (h-b) 1 := by
  have t := Nat.mul_div_le (h+b) p
  have a := Nat.mul_le_mul_right ((h+b)/p) hp
  have c := Nat.mul_le_mul_right b hp
  constructor
  · omega
  by_cases z : (h+b)/p-b ≤ 1
  · rw [max_eq_right z,mul_one];omega
  rw [max_eq_left (by omega : 1 ≤ (h+b)/p-b),Nat.mul_sub]
  omega

theorem initialOfProduct {v : Series} {i : ℕ} (a : coeff i (u*v) ≠ 0) :
    ∃ j ≤ i, coeff j v ≠ 0 := by
  rw [coeff_mul] at a
  obtain ⟨⟨k,j⟩,mem,e⟩ := exists_ne_zero_of_sum_ne_zero a
  have t : k+j = i := mem_antidiagonal.mp mem
  exact ⟨j,by omega,right_ne_zero_of_mul e⟩

theorem systemOrder (hp : 2 ≤ p) (sys : sectionSystem p L) :
    ∃ C : ℕ, ∀ h : ℕ, ∀ u ∈ shifts h L, u ≠ 0 → ∃ j ≤ C*(h+1), coeff j u ≠ 0 := by
  obtain ⟨fin,D,b,nz,step⟩ := sys
  let : FiniteDimensional K (shifts (b+p) L) := shiftFinite _ fin
  obtain ⟨C,test⟩ := finiteDetection (shifts (b+p) L)
  have aux (h : ℕ) : ∀ u ∈ shifts h L, u ≠ 0 →
      ∃ j < C*max (h-b) 1, coeff j u ≠ 0 := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro u hu ne
      by_cases small : h ≤ b+p
      · obtain ⟨j,t,e⟩ := test u (shiftBound small (by rfl) hu) ne
        exact ⟨j,t.trans_le (Nat.le_mul_of_pos_right _ (by omega)),e⟩
      obtain ⟨lt,room⟩ := shrinkHeight hp (lt_of_not_ge small)
      have pos : 0 < p := by omega
      obtain ⟨r,hr,v⟩ := someSection pos (mul_ne_zero nz ne)
      obtain ⟨i,it,a⟩ := ih _ lt _ (sectionShifts pos hr (shiftLift D step hu)) v
      rw [residueCoeff] at a
      obtain ⟨j,hj,t⟩ := initialOfProduct a
      have g := Nat.mul_le_mul_left p (show i+1 ≤ _ from it)
      rw [Nat.mul_add,mul_one,mul_left_comm p C] at g
      have := g.trans (Nat.mul_le_mul_left C room)
      exact ⟨j,by omega,t⟩
  refine ⟨C,?_⟩
  intro h u mem ne
  obtain ⟨j,t,a⟩ := aux h u mem ne
  exact ⟨j,t.le.trans (Nat.mul_le_mul_left _ (by omega)),a⟩

theorem systemPowers {I : Type} [Fintype I] (hp : 0 < p) {y : I → Series}
    (mem : ∀ i, inSystem p (y i)) (e : I → ℕ) : inSystem p (powers y e) := by
  unfold powers
  generalize (univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => rw [prod_empty];exact ⟨_,systemOne hp,rfl⟩
  | @insert i t hi ih =>
    rw [prod_insert hi]
    exact systemProduct hp (systemPow hp (mem _) _) ih

theorem contactBySections {I : Type} [Fintype I] (hp : p.Prime) {y : I → Series}
    (fix : ∀ i, y i ∈ fixedMod p) (li : LinearIndependent K (cl ∘ y))
    (mem : ∀ i, inSystem p (y i)) : contactList y := by
  intro d
  let f (e : I → Fin (d+1)) := powers y (fun i => (e i).val)
  obtain ⟨L,sys,sub⟩ := systemFinite hp.pos (Set.range f) (Set.finite_range f)
    (by rintro _ ⟨e,rfl⟩;exact systemPowers hp.pos mem _)
  obtain ⟨C,estimate⟩ := systemOrder hp.two_le sys
  refine ⟨C,?_⟩
  intro h P ne deg
  apply estimate h _ _ (fixedTest hp fix li ne)
  rw [testExpansion]
  apply Submodule.sum_mem
  intro a ha
  apply smul_mem
  apply shiftMem _ (deg a ha).1
  exact sub ⟨fun i => ⟨a (some i),Nat.lt_succ_of_le (coordBound deg ha i)⟩,rfl⟩
end ArticleI
