import ArticleOne.I4ContactoCutGrowth
import Exact.Common
open ArticleI Finset Polynomial
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {F : Type*} [NormedField F] {S : Alphabet} {f : Series} {α : K}
variable (φ : K →+* F)

theorem pieceCost (hs : PrimeSet S) (a : Data S f) (j : a.L) (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ M H : ℕ, 0 < M → H ≤ 4^M →
      ∃ n : ℕ, n*M^2 ≤ C*H ∧ FractionBound s α n (piece hs a j H (M^(Fintype.card S+2))) := by
  obtain ⟨s,k,u⟩ := growthRow hs a j
  obtain ⟨v,l,g⟩ := placeDilations φ lt (seedAllowed j.val)
  refine ⟨s ∪ v,2^Fintype.card S*(k+l+1),?_⟩
  intro M H hm hi
  let P := inversePrefix hs H (M^(Fintype.card S+2)) (a.U j)
  let T := P.support
  have mw := pow_pos hm (Fintype.card S+2)
  have cut (i) (h : i ∈ T) : index S i * M^(Fintype.card S+2) < H := by
    have e := MvPolynomial.mem_support_iff.mp h
    change (inversePrefix hs H (M^(Fintype.card S+2)) (a.U j)).coeff i ≠ 0 at e
    rw [prefixCoefficient hs H mw] at e
    by_contra v
    exact e (if_neg v)
  have size := alphabetCount hs hi T (fun i h =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ mw) (cut i h))
  by_cases empty : T = ∅
  · have eq : P = 0 := MvPolynomial.support_eq_empty.mp empty
    refine ⟨0,by simp,?_⟩
    change FractionBound _ _ _ (applyOp _ P (basisSeed j.val))
    rw [eq,opZero]
    exact fractionZero
  obtain ⟨j₀,hj⟩ := nonempty_iff_ne_empty.mpr empty
  let A := H/M^(Fintype.card S+2)
  have small (i) (h : i ∈ T) : index S i ≤ A :=
    (Nat.le_div_iff_mul_le mw).mpr (cut i h).le
  have one : 1 ≤ A := (indexPos hs j₀).trans_le (small j₀ hj)
  refine ⟨T.card*((k+l)*A+1),?_,?_⟩
  · calc
      _ ≤ ((2*M)^Fintype.card S*((k+l)*A+A))*M^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul size (Nat.add_le_add_left one _))
      _ = 2^Fintype.card S*(k+l+1)*(A*M^(Fintype.card S+2)) := by rw [mul_pow,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self H (M^(Fintype.card S+2)))
  · apply fractionFinset
    intro i h
    have low := small i h
    have price := u (index S i) i (Nat.lt_two_pow_self)
    have co : P.coeff i = MvPowerSeries.coeff i (a.U j) := by
      rw [show P = _ from rfl,prefixCoefficient hs H mw,ite_eq_left (cut i h)]
    rw [co,Nat.add_mul]
    exact fractionSmul (Weight.raise (weightExtend subset_union_left price)
      (Nat.mul_le_mul_left _ low))
      (fractionRaise (g _ (indexPos hs i)) subset_union_right (Nat.mul_le_mul_left _ low))

theorem cutCost (hs : PrimeSet S) (a : Data S f) (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ M H : ℕ, 0 < M → M^2 ≤ H → H ≤ 4^M →
      ∃ n : ℕ, n*M^2 ≤ C*H ∧ FractionBound s α n (cut hs a H (M^(Fintype.card S+2))) := by
  choose u k b using fun j => pieceCost φ hs a j lt
  refine ⟨univ.biUnion u,Fintype.card a.L*((∑ j,k j)+1),?_⟩
  intro M H hm low hi
  choose n e g using fun j => b j M H hm hi
  refine ⟨(univ : Finset a.L).card*((∑ j,n j)+1),?_,?_⟩
  · rw [card_univ,mul_assoc,mul_assoc,add_mul,add_mul,one_mul,one_mul,sum_mul,sum_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sum_le_sum fun i _ => e i) low)
  · unfold cut expression
    apply fractionFinset
    intro i hi'
    exact fractionRaise (g i) (subset_biUnion_of_mem u hi') (single_le_sum (fun _ _ => Nat.zero_le _) hi')
