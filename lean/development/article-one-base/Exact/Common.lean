import Exact.PrefixCost
import Exact.Inputs

/-! Common denominator for a finite list of complete prefixes.
The numerator degrees and the costs of the specialized entries are
bounded by the very same integer. -/
noncomputable section
namespace ArticleI
open scoped Classical
open Finset Polynomial
variable {ι : Type} {s : Constants} {α : K} {τ : ι → Series}

theorem weightProduct (T : Finset ι) (n : ι → ℕ) (f : ι → K)
    (h : ∀ i, Weight s (n i) (f i)) :
    Weight s (∑ i ∈ T, n i) (∏ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty];exact .one
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact .mul (h i) ih

structure CommonFraction (s : Constants) (α : K) (m : ℕ) (τ : ι → Series) where
  D : K[X]
  N : ι → K[X]
  zero : D.eval 0 ≠ 0
  regular : D.eval α ≠ 0
  degree : D.natDegree ≤ m
  numerators : ∀ i, (N i).natDegree ≤ m
  equation : ∀ i, (D : Series) * τ i = (N i : Series)
  denCost : Weight s m (D.eval α)
  numCost : ∀ i, Weight s m ((N i).eval α)

variable [Fintype ι]

theorem combineFractions (n : ι → ℕ) (h : ∀ i, FractionBound s α (n i) (τ i)) :
    Nonempty (CommonFraction s α (∑ i, n i) τ) := by
  choose N D e v b a c g using h
  let R (i : ι) := ∏ j ∈ univ.erase i, D j
  have eq (i : ι) : (∏ j, D j) = D i * R i := (mul_prod_erase _ _ (mem_univ i)).symm
  have deg (t : Finset ι) : (∏ i ∈ t, D i).natDegree ≤ ∑ i ∈ t, n i :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun i _ => a i))
  refine ⟨⟨∏ i, D i,fun i => N i * R i,?_,?_,deg _,?_,?_,?_,?_⟩⟩
  · rw [eval_prod];exact prod_ne_zero_iff.mpr (fun i _ => (e i).1)
  · rw [eval_prod];exact prod_ne_zero_iff.mpr (fun i _ => v i)
  · intro i
    rw [← add_sum_erase _ _ (mem_univ i)]
    exact natDegree_mul_le.trans (Nat.add_le_add (b i) (deg _))
  · intro i
    rw [eq i,Polynomial.coe_mul,Polynomial.coe_mul,← (e i).2];ring
  · rw [eval_prod]
    exact weightProduct _ n _ g
  · intro i
    rw [← add_sum_erase _ _ (mem_univ i),eval_mul,show R i = _ from rfl,eval_prod]
    exact .mul (c i) (weightProduct _ n _ g)

theorem commonPrefix {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {f : ι → Series} (hs : PrimeSet {p,q}) (a : ∀ i, PrefixData {p,q} (f i))
    (lt : ‖embed α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ M H : ℕ, 0 < M → H ≤ 4^M →
      ∃ m : ℕ, m*M^3 ≤ C*H ∧ Nonempty (CommonFraction s α m (cutList hs a H M)) := by
  choose u k b using fun i => prefixCost hp hq ne hs (a i) lt
  refine ⟨univ.biUnion u,∑ i, k i,?_⟩
  intro M H hm hi
  choose n e g using fun i => b i M H hm hi
  refine ⟨∑ i, n i,?_,combineFractions n fun i =>
    fractionRaise (g i) (subset_biUnion_of_mem u (mem_univ i)) le_rfl⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => e i
end ArticleI
