import Exact.Fraction

/-! Complexity of the complete rational prefix on a pair of primes. -/
noncomputable section
namespace ArticleI
open scoped Classical
open Finset
variable {p q M H : ℕ} {S : Alphabet} {f : Series} {α : K}

theorem smoothCount (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hs : PrimeSet {p,q}) (hi : H ≤ 4^M)
    (T : Finset (↥({p,q} : Alphabet) →₀ ℕ)) (lt : ∀ i ∈ T, index {p,q} i < H) :
    T.card ≤ (2*M)^2 := by
  let X := (range (2*M)) ×ˢ (range (2*M))
  let v (a : ℕ × ℕ) := p^a.1*q^a.2
  have sub : T.image (index {p,q}) ⊆ X.image v := by
    intro x h
    obtain ⟨i,mem,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,e⟩ := smoothPair ne (show Smooth {p,q} (index {p,q} i) from ⟨_,rfl⟩)
    have cut := lt_of_lt_of_le (lt i mem) hi
    rw [e,show 4^M = 2^(2*M) by rw [pow_mul];rfl] at cut
    have low : 2^a ≤ p^a*q^b := le_trans (Nat.pow_le_pow_left hp.two_le _)
      (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
    have low' : 2^b ≤ p^a*q^b := le_trans (Nat.pow_le_pow_left hq.two_le _)
      (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,e.symm⟩
    · exact lt_of_not_ge (fun h => cut.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans low))
    · exact lt_of_not_ge (fun h => cut.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans low'))
  have e := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective T (indexInj hs),card_product,card_range] at e
  simpa only [pow_two] using e

theorem prefixIndex (hs : PrimeSet S) (a : PrefixData S f) (H W : ℕ) (hw : 0 < W)
    (i) (h : i ∈ (inversePrefix hs H W a.U).support) : index S i * W < H := by
  have e := MvPolynomial.mem_support_iff.mp h
  rw [prefixCoefficient hs H hw] at e
  by_contra v
  exact e (if_neg v)

theorem prefixCost (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hs : PrimeSet {p,q}) (a : PrefixData {p,q} f) (lt : ‖embed α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ M H : ℕ, 0 < M → H ≤ 4^M →
      ∃ n : ℕ, n*M^3 ≤ C*H ∧ FractionBound s α n (prefixAt hs a H (M^5)) := by
  obtain ⟨s,k,u⟩ := growthInverse hs a
  obtain ⟨v,l,g⟩ := fractionDilations lt a.rhs
  refine ⟨s ∪ v,4*(k+l+1),?_⟩
  intro M H hm hi
  let P := inversePrefix hs H (M^5) a.U
  let T := P.support
  have mw := pow_pos hm 5
  have cut := prefixIndex hs a H _ mw
  have size := smoothCount hp hq ne hs hi T (fun i h =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ mw) (cut i h))
  by_cases empty : T = ∅
  · have eq : P = 0 := MvPolynomial.support_eq_empty.mp empty
    refine ⟨0,by simp,?_⟩
    change FractionBound _ _ _ (applyOp _ P _)
    rw [eq,opZero]
    exact fractionZero
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
  let A := H/M^5
  have small (i) (h : i ∈ T) : index {p,q} i ≤ A :=
    (Nat.le_div_iff_mul_le mw).mpr (cut i h).le
  have one : 1 ≤ A := (indexPos hs j).trans_le (small j hj)
  refine ⟨T.card*((k+l)*A+1),?_,?_⟩
  · calc
      _ ≤ ((2*M)^2*((k+l)*A+A))*M^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul size (Nat.add_le_add_left one _))
      _ = 4*(k+l+1)*(A*M^5) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self H (M^5))
  · apply fractionFinset
    intro i h
    have low := small i h
    have price := u (index {p,q} i) i (Nat.lt_two_pow_self)
    have co : P.coeff i = MvPowerSeries.coeff i a.U := by
      rw [show P = _ from rfl,prefixCoefficient hs H mw,if_pos (cut i h)]
    rw [co,Nat.add_mul]
    exact fractionSmul (Weight.raise (weightExtend subset_union_left price)
      (Nat.mul_le_mul_left _ low))
      (fractionRaise (g _ (indexPos hs i)) subset_union_right (Nat.mul_le_mul_left _ low))
end ArticleI
