import Exact.Growth

/-! A single logarithmic cost bound valid for the entire family of
rational prefixes, including every coefficient beyond the cutoff. -/
noncomputable section
namespace ArticleI
open scoped Classical
open Finset
variable {S : Alphabet} {f : Series}

theorem growthPrefixes (hs : PrimeSet S) (a : PrefixData S f) :
    ∃ (s : Constants) (k : ℕ), ∀ H W, 0 < W → ∀ t n : ℕ, n < 2^t →
      Weight s (k*t) (PowerSeries.coeff n (prefixAt hs a H W)) := by
  obtain ⟨s,k,b⟩ := growthRHS a.rhs
  obtain ⟨u,l,c⟩ := growthInverse hs a
  refine ⟨u ∪ s,l+k+1,?_⟩
  intro H W hw t n hn
  let R := applyOp S a.Q f
  let P := inversePrefix hs H W a.U
  let T := P.support.filter (fun i => index S i ≤ n)
  have size : T.card ≤ 2^t := by
    apply le_trans _ (le_of_eq (card_range (2^t)))
    exact card_le_card_of_injOn (index S)
      (fun i hi => mem_range.mpr (lt_of_le_of_lt (mem_filter.mp hi).2 hn))
      (indexInj hs).injOn
  have eq : PowerSeries.coeff n (prefixAt hs a H W) =
      ∑ i ∈ T, P.coeff i * PowerSeries.coeff n (V (index S i) R) := by
    simp only [prefixAt,applyOp,map_sum,PowerSeries.coeff_smul,smul_eq_mul]
    symm
    apply Finset.sum_subset (show T ⊆ P.support from filter_subset _ _)
    intro i hi ne
    have nd : n < index S i := lt_of_not_ge (fun e => ne (mem_filter.mpr ⟨hi,e⟩))
    have z := a.rhs.1
    rw [V,PowerSeries.coeff_mk,Nat.div_eq_of_lt nd,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,z,ite_self,mul_zero]
  rw [eq,Nat.add_mul,one_mul,Nat.add_mul]
  apply Weight.sum _ _ size
  intro i hi
  have lt := lt_of_le_of_lt (mem_filter.mp hi).2 hn
  apply Weight.mul
  · rw [show P = _ from rfl,prefixCoefficient hs H hw]
    split
    · exact weightExtend subset_union_left (c t i lt)
    · exact .zero _
  · rw [V,PowerSeries.coeff_mk]
    split
    · exact weightExtend subset_union_right (b t _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn))
    · exact .zero _

theorem growthTails (hf : SolutionOn S f) (a : PrefixData S f) :
    ∃ (s : Constants) (k : ℕ), ∀ H W, 0 < W → ∀ t n : ℕ, n < 2^t →
      Weight s (k*t) (PowerSeries.coeff n (f - prefixAt hf.1 a H W)) := by
  obtain ⟨s,k,h⟩ := growthSolution hf
  obtain ⟨u,l,b⟩ := growthPrefixes hf.1 a
  refine ⟨s ∪ u,k+l+1,?_⟩
  intro H W hw t n hn
  rw [map_sub]
  by_cases ht : t = 0
  · rw [ht,pow_zero] at hn
    rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,prefixAt,opNormalized _ a.rhs.1,sub_zero,hf.2.1]
    exact .zero _
  rw [Nat.add_mul,one_mul,Nat.add_mul,sub_eq_add_neg]
  exact .raise (weightAdd (Weight.raise (weightExtend subset_union_left (h t n hn))
    (Nat.le_add_right _ (l*t))) (Weight.raise (Weight.neg (weightExtend subset_union_right
    (b H W hw t n hn))) (Nat.le_add_left _ _))) (by omega)
end ArticleI
