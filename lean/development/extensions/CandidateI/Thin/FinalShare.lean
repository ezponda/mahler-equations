import CandidateI.Thin.FinalBasis
import Exact.SectionFamily

/-!
# Theorem `thin` of Article I: the share of `p` in the symbols of the fixed functions

Article I, `papers/I/thin.tex`, Section `thinplan`, "The share of `p` in `𝐲`". The section family
(property (F2) of Section `rotinv`, `ArticleI.sectionFamily`) gives an operator `D` with
`X_p ∣ 1 - D` clearing the functions fixed by the rotations of `p`-power order. The rationality
criterion for symbols (`actionCriterion`) transfers the property to the given symbols:
`D · B_Θ` is a polynomial for every label `Θ`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators Finset
open I4Descenso.PrintedRotation (widenSymbol widenSymbol_regular)
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

section Extend
variable {S : Alphabet} {L L' : Labels}

/-- A symbol over the labels `L`, extended by zero. -/
def zeroExt (L' : Labels) (C : L → RowRing S) : L' → RowRing S :=
  fun l => if h : l.val ∈ L then C ⟨l.val, h⟩ else 0

theorem zeroExt_regular {C : L → RowRing S} (reg : ∀ l, RegularOperator S (C l)) (l : L') :
    RegularOperator S (zeroExt L' C l) := by
  unfold zeroExt
  split_ifs
  · exact reg _
  · exact ⟨0, 1, by simp, by simp⟩

theorem operateRow_zero (hs : PrimeSet S) (f : Series) : operateRow hs (0 : RowRing S) f = 0 :=
  map_zero (operatorSeries hs f)

theorem zeroExt_action (hs : PrimeSet S) (sub : L ⊆ L') (C : L → RowRing S) :
    action hs (zeroExt L' C) = action hs C := by
  let G : Option Label → Series := fun o =>
    if h : o ∈ L then operateRow hs (C ⟨o, h⟩) (basisSeed o) else 0
  have e1 : action hs (zeroExt L' C) = ∑ o ∈ L', G o := by
    rw [← sum_coe_sort L' G]
    refine sum_congr rfl fun l _ => ?_
    simp only [zeroExt, G]
    split_ifs
    · rfl
    · exact operateRow_zero hs _
  have e2 : action hs C = ∑ o ∈ L, G o := by
    rw [← sum_coe_sort L G]
    refine sum_congr rfl fun l _ => ?_
    simp only [G]
    rw [dite_eq_left l.property]
  rw [e1, e2]
  refine (sum_subset sub fun o _ h => ?_).symm
  exact dite_eq_right h

end Extend

variable {S : Alphabet} {L : Labels}

theorem action_mul (hs : PrimeSet S) (D : MvPolynomial S K) (C : L → RowRing S) :
    action hs (fun l => (D : RowRing S) * C l) = applyOp S D (action hs C) := by
  obtain ⟨m, hm⟩ := opLinear hs D
  rw [← hm, action, action, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hm, operateRow_polynomial_mul]

theorem regular_mul (D : MvPolynomial S K) {C : RowRing S} (reg : RegularOperator S C) :
    RegularOperator S ((D : RowRing S) * C) := by
  obtain ⟨N, D', d, eq⟩ := reg
  refine ⟨D * N, D', d, ?_⟩
  rw [MvPolynomial.coe_mul, ← eq]
  ring

theorem regular_poly (N : MvPolynomial S K) : RegularOperator S (N : RowRing S) :=
  ⟨N, 1, by simp, by simp⟩

theorem action_solution (hs : PrimeSet S) {C : L → RowRing S}
    (reg : ∀ l, RegularOperator S (C l)) : SolutionOn S (action hs C) := by
  obtain ⟨D, N, one, h⟩ := commonVector (fun _ : Unit => C) fun _ => reg
  refine ⟨hs, action_zero hs C, D, ?_, ?_⟩
  · intro e
    simp [e] at one
  · rw [action_clear hs C D (N ()) (h ())]
    exact expressionAllowed hs _

/-- **The operator with a section at `p` clears the given symbols.** -/
theorem section_symbol (hs : PrimeSet S) (x : S) {J : Type} [Fintype J] {B : J → L → RowRing S}
    (reg : ∀ j l, RegularOperator S (B j l)) (fix : ∀ j, action hs (B j) ∈ fixedMod x.val) :
    ∃ (T : Alphabet) (h : S ⊆ T) (D : MvPolynomial S K), PrimeSet T ∧ MvPolynomial.X x ∣ 1 - D ∧
      ∀ j l, ∃ M : MvPolynomial T K,
        ((widen h D : MvPolynomial T K) : RowRing T) * widenSymbol h (B j l) = M := by
  obtain ⟨T, L', h, D, N, ht, sec, eq, -⟩ :=
    sectionFamily hs x (fun j => action_solution hs (reg j)) fix
  refine ⟨T, h, D, ht, sec, fun j l => ?_⟩
  let LL : Labels := L ∪ L'
  let C₁ : LL → RowRing T := zeroExt LL fun l : L => (widen h D : RowRing T) * widenList h B j l
  let C₂ : LL → RowRing T := zeroExt LL fun l : L' => (N j l : RowRing T)
  let A : Bool → LL → RowRing T := fun b => if b then C₁ else C₂
  let c : Bool → K := fun b => if b then 1 else -1
  have regA : ∀ b l, RegularOperator T (A b l) := by
    intro b l
    cases b
    · exact zeroExt_regular (fun l => regular_poly _) l
    · exact zeroExt_regular (fun l => regular_mul _ (widen_regular h reg j l)) l
  have a1 : action ht C₁ = applyOp T (widen h D) (action hs (B j)) := by
    rw [zeroExt_action ht subset_union_left, action_mul, widen_action h hs ht reg]
  have a2 : action ht C₂ = applyOp T (widen h D) (action hs (B j)) := by
    rw [zeroExt_action ht subset_union_right, polynomialAction, eq j]
  have rat : (∑ b, c b • action ht (A b)) ∈ rational := by
    have e : (∑ b, c b • action ht (A b)) = 0 := by
      rw [Fintype.sum_bool]
      change (1 : K) • action ht C₁ + (-1 : K) • action ht C₂ = 0
      rw [a1, a2, one_smul, neg_one_smul, add_neg_cancel]
    rw [e]
    exact rational.zero_mem
  obtain ⟨P, hP⟩ := (mem_polynomialRows).mp ((actionCriterion ht A regA c).mp rat
    ⟨l.val, mem_union_left _ l.property⟩)
  rw [Fintype.sum_bool] at hP
  change (P : RowRing T) = (1 : K) • C₁ _ + (-1 : K) • C₂ _ at hP
  have e1 : C₁ ⟨l.val, mem_union_left _ l.property⟩ =
      (widen h D : RowRing T) * widenList h B j l := dite_eq_left l.property
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial T K,
      C₂ ⟨l.val, mem_union_left _ l.property⟩ = (Q : RowRing T) := by
    simp only [C₂, zeroExt]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by simp⟩
  refine ⟨P + Q, ?_⟩
  rw [e1, hQ, one_smul, neg_one_smul] at hP
  rw [MvPolynomial.coe_add, hP]
  change (widen h D : RowRing T) * widenList h B j l = _
  ring

end
end CandidateI.Thin.Final
