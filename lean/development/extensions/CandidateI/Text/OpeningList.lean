import CandidateI.Opening.PascalPlaces
import CandidateI.Text.SparseExample

/-!
# Article I, Section 1: the second proof for the opening example

"For the values there are two proofs. Theorem A(1) uses the two exponent directions and avoids linear forms in logarithms. Theorem 14.1 uses the polynomial right-hand side and allows any
number of directions. Both prove the following conjecture for this list."

`opening_list` is the conclusion for `G(α), G(α²), G(α³)` deduced from Theorem 14.1. The proof by Theorem A(1) is `CandidateI.Principal.abstract_statement`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto MvPolynomial
open CandidateI.Opening (absolute_V)
open scoped Classical

namespace CandidateI.Text.OpeningList
noncomputable section

/-- The symbol `1/(1 - X_2 - X_3)`. -/
def symbol : RowRing pair := (pascalOperator : RowRing pair)⁻¹

theorem operator_mul : (pascalOperator : RowRing pair) * symbol = 1 := by
  refine MvPowerSeries.mul_inv_cancel _ ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, ← constantCoeff_eq]
  simp [pascalOperator]

/-- The numerators `1, X_2, X_3`. -/
def numerator : Fin 3 → MvPolynomial pair K := ![1, X ⟨2, by simp [ArticleI.pair]⟩, X ⟨3, by simp [ArticleI.pair]⟩]

/-- The symbols of `G(z), G(z²), G(z³)`. -/
def list (i : Fin 3) : RowRing pair := (numerator i : RowRing pair) * symbol

theorem list_regular (i : Fin 3) : RegularOperator pair (list i) :=
  ⟨numerator i, pascalOperator, by simp [pascalOperator], by rw [list, mul_left_comm, operator_mul, mul_one]⟩

theorem list_action {G : Series} (hG : Pascal G) (i : Fin 3) : operateRow primePair (list i) PowerSeries.X = V (![1, 2, 3] i) G := by
  have e : operateRow primePair symbol PowerSeries.X = G :=
    operateRow_from_inverse primePair pascalOperator symbol (by rw [mul_comm]; exact operator_mul) hG.1 (by rw [pascalAction, hG.2])
  rw [list, ← operateRow_polynomial_mul, e]
  fin_cases i
  · change applyOp pair 1 G = V 1 G
    rw [opOne, Vone]
  · exact opVar _ G
  · exact opVar _ G

/-- A combination `∑ c_i X^{a_i}/(1 - X_2 - X_3)` is a polynomial only if `c` is a multiple of `(1, -1, -1)`: put `X_2 = 1, X_3 = 0` and `X_2 = 0, X_3 = 1` in the numerator. -/
theorem relation {c : Fin 3 → K} (h : ∑ i, c i • list i ∈ Operators.polynomialRows pair) : c 1 = -c 0 ∧ c 2 = -c 0 := by
  obtain ⟨Q, hQ⟩ := Operators.mem_polynomialRows.mp h
  have sum : ((∑ i, c i • numerator i : MvPolynomial pair K) : RowRing pair) = ∑ i, c i • (numerator i : RowRing pair) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul]
  have back : (pascalOperator : RowRing pair) * ∑ i, c i • list i = ∑ i, c i • (numerator i : RowRing pair) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [list, mul_smul_comm, mul_left_comm, operator_mul, mul_one]
  have e : (∑ i, c i • numerator i : MvPolynomial pair K) = pascalOperator * Q := by
    refine MvPolynomial.coe_injective pair K ?_
    rw [MvPolynomial.coe_mul, hQ, back]
    exact sum
  have e2 := congrArg (eval fun s : pair => if s.val = 2 then (1 : K) else 0) e
  have e3 := congrArg (eval fun s : pair => if s.val = 3 then (1 : K) else 0) e
  simp [Fin.sum_univ_three, numerator, pascalOperator, MvPolynomial.smul_eval] at e2 e3
  exact ⟨by linear_combination e2, by linear_combination e3⟩

theorem relation_holds : ∑ i, (![1, -1, -1] : Fin 3 → K) i • list i = 1 := by
  rw [Fin.sum_univ_three]
  have e : ((1 : MvPolynomial pair K) : RowRing pair) - (X ⟨2, by simp [ArticleI.pair]⟩ : MvPolynomial pair K) - (X ⟨3, by simp [ArticleI.pair]⟩ : MvPolynomial pair K) = pascalOperator := by
    let c : MvPolynomial ArticleI.pair K →+* RowRing ArticleI.pair := MvPolynomial.coeToMvPowerSeries.ringHom
    change c 1 - c (X _) - c (X _) = c pascalOperator
    rw [← map_sub, ← map_sub]
    rfl
  have f := operator_mul
  rw [← e, sub_mul, sub_mul] at f
  simpa [list, numerator, sub_eq_add_neg] using f

theorem pair_independent {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    LinearIndependent K fun l : Fin 2 => (Operators.polynomialRows pair).mkQ (list (![i, j] l)) := by
  refine Fintype.linearIndependent_iff.mpr fun d hd => ?_
  let c : Fin 3 → K := fun x => if x = i then d 0 else if x = j then d 1 else 0
  have ci : c i = d 0 := ite_eq_left rfl
  have cj : c j = d 1 := by simp [c, ij.symm]
  have ck : c k = 0 := by simp [c, ik.symm, jk.symm]
  have all : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [ij, ik]), Finset.card_insert_of_notMem (by simp [jk]), Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
  have sum : ∑ x, c x • list x = d 0 • list i + d 1 • list j := by
    rw [all, Finset.sum_insert (by simp [ij, ik]), Finset.sum_insert (by simp [jk]), Finset.sum_singleton, ci, cj, ck, zero_smul, add_zero]
  have mem : ∑ x, c x • list x ∈ Operators.polynomialRows pair := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, sum, map_add, map_smul, map_smul]
    simpa [Fin.sum_univ_two] using hd
  obtain ⟨r1, r2⟩ := relation mem
  have c0 : c 0 = 0 := by
    fin_cases k
    · exact ck
    · exact neg_eq_zero.mp (r1.symm.trans ck)
    · exact neg_eq_zero.mp (r2.symm.trans ck)
  have zero (x : Fin 3) : c x = 0 := by
    fin_cases x
    · exact c0
    · exact r1.trans (by rw [c0, neg_zero])
    · exact r2.trans (by rw [c0, neg_zero])
  intro l
  fin_cases l
  · exact ci.symm.trans (zero i)
  · exact cj.symm.trans (zero j)

/-- **Section 1, "The opening example"**, by Theorem 14.1. Let `G(0) = 0` and `G(z) = z + G(z²) + G(z³)`, and let `α` be algebraic with `0 < |α| < 1`. The transcendence degree of `G(α), G(α²), G(α³)` is two,
the rank of `G(z), G(z²), G(z³)` (`CandidateI.Opening.classes_rank`); any two of the values are algebraically independent; and the equation generates every relation among the three.
Uses: input (b), through Theorem 14.1 (`CandidateI.Principal.theorem_14_1`) alone. -/
theorem opening_list [ExternalInput.Logarithms] {G : Series} (zero : PowerSeries.constantCoeff G = 0) (eq : G = PowerSeries.X + V 2 G + V 3 G) {α : K} (nz : α ≠ 0)
    (lt : ‖embed α‖ < 1) :
    let g : ℂ → ℂ := fun w => ∑' n, embed (PowerSeries.coeff n G) * w ^ n
    let y : Fin 3 → ℂ := ![g (embed α), g (embed α ^ 2), g (embed α ^ 3)]
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = 2 ∧
      (∀ i j : Fin 3, i ≠ j → AlgebraicIndependent K ![y i, y j]) ∧
      RingHom.ker (aeval y : MvPolynomial (Fin 3) K →ₐ[K] ℂ).toRingHom = Ideal.span {X 0 - X 1 - X 2 - C α} := by
  intro g y
  have hG : Pascal G := (CandidateI.PrincipalNotation.pascal_iff G).mp ⟨zero, eq⟩
  obtain ⟨val, -, -⟩ := CandidateI.Text.SparseExample.joint_list primePair list list_regular α nz lt
  have same (i : Fin 3) : ∑' a : pair →₀ ℕ, embed (MvPowerSeries.coeff a (list i)) * embed α ^ index pair a = y i := by
    have h := val i
    rw [list_action hG] at h
    fin_cases i
    · have h' := (absolute_V one_pos).mp h
      rw [pow_one] at h'
      exact h'.1.tsum_eq.symm
    · exact ((absolute_V two_pos).mp h).1.tsum_eq.symm
    · exact ((absolute_V three_pos).mp h).1.tsum_eq.symm
  have pairs (i j : Fin 3) (ij : i ≠ j) : AlgebraicIndependent K ![y i, y j] := by
    obtain ⟨k, ik, jk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | decide
    have h := (CandidateI.Text.SparseExample.joint_list primePair (fun l : Fin 2 => list (![i, j] l)) (fun l => list_regular _) α nz lt).2.2 (pair_independent ij ik jk)
    convert h using 1
    funext l
    fin_cases l
    · exact (same i).symm
    · exact (same j).symm
  obtain ⟨-, rank, ideal⟩ := CandidateI.Principal.theorem_14_1 primePair list list_regular (fun _ => 0) α nz lt
  simp only [map_zero, zero_add, sub_zero, same] at rank ideal
  have form (t : K) : (∑ i, C (t * (![1, -1, -1] : Fin 3 → K) i) * X i - C (t * α) : MvPolynomial (Fin 3) K) = C t * (X 0 - X 1 - X 2 - C α) := by
    rw [Fin.sum_univ_three]
    change C (t * 1) * X 0 + C (t * -1) * X 1 + C (t * -1) * X 2 - C (t * α) = _
    rw [mul_one, mul_neg_one, C_neg, C_mul]
    ring
  have one_value (t : K) : embed (t * α) = ∑' a : pair →₀ ℕ, embed (MvPowerSeries.coeff a (∑ i, (t * (![1, -1, -1] : Fin 3 → K) i) • list i)) * embed α ^ index pair a := by
    have e : ∑ i, (t * (![1, -1, -1] : Fin 3 → K) i) • list i = t • (1 : RowRing pair) := by
      rw [← relation_holds, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    have one : ∑' a : pair →₀ ℕ, embed (MvPowerSeries.coeff a (t • (1 : RowRing pair))) * embed α ^ index pair a =
        embed (MvPowerSeries.coeff 0 (t • (1 : RowRing pair))) * embed α ^ index pair 0 :=
      tsum_eq_single 0 fun a ha => by rw [map_smul, MvPowerSeries.coeff_one, ite_eq_right ha, smul_zero, map_zero, zero_mul]
    have index0 : index pair 0 = 1 := by simp [index]
    rw [e, one, map_smul, MvPowerSeries.coeff_one, ite_eq_left rfl, smul_eq_mul, mul_one, index0, pow_one, map_mul]
  have move (ξ : Fin 3 → ℂ) (e : ξ = y) {d : Cardinal} (h : Algebra.trdeg K (IntermediateField.adjoin K (Set.range ξ)) = d) :
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = d := by
    rw [← e]
    exact h
  refine ⟨(move _ (funext fun i => by
    rw [map_zero, zero_add]
    exact same i) rank).trans ?_, pairs, ideal.trans (le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))⟩
  · have li := pair_independent (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    have sp : Submodule.span K (Set.range fun i => (Operators.polynomialRows pair).mkQ (list i)) =
        Submodule.span K (Set.range fun l : Fin 2 => (Operators.polynomialRows pair).mkQ (list (![1, 2] l))) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨i, rfl⟩
        have m1 : (Operators.polynomialRows pair).mkQ (list 1) ∈
            Submodule.span K (Set.range fun l : Fin 2 => (Operators.polynomialRows pair).mkQ (list (![1, 2] l))) := Submodule.subset_span ⟨0, rfl⟩
        have m2 : (Operators.polynomialRows pair).mkQ (list 2) ∈
            Submodule.span K (Set.range fun l : Fin 2 => (Operators.polynomialRows pair).mkQ (list (![1, 2] l))) := Submodule.subset_span ⟨1, rfl⟩
        fin_cases i
        · have r : (Operators.polynomialRows pair).mkQ (list 0) = (Operators.polynomialRows pair).mkQ (list 1) + (Operators.polynomialRows pair).mkQ (list 2) := by
            rw [← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            have e := relation_holds
            rw [Fin.sum_univ_three] at e
            change (1 : K) • list 0 + (-1 : K) • list 1 + (-1 : K) • list 2 = 1 at e
            rw [one_smul, neg_one_smul, neg_one_smul] at e
            refine Operators.mem_polynomialRows.mpr ⟨1, ?_⟩
            rw [MvPolynomial.coe_one, ← e]
            abel
          change (Operators.polynomialRows pair).mkQ (list 0) ∈ _
          rw [r]
          exact Submodule.add_mem _ m1 m2
        · exact m1
        · exact m2
      · rintro _ ⟨l, rfl⟩
        exact ⟨![1, 2] l, rfl⟩
    rw [sp, finrank_span_eq_card li, Fintype.card_fin]
    norm_num
  · rintro _ ⟨c, k, mem, hk, rfl⟩
    obtain ⟨r1, r2⟩ := relation mem
    obtain ⟨t, rfl⟩ : ∃ t : K, c = fun i => t * (![1, -1, -1] : Fin 3 → K) i := by
      refine ⟨c 0, funext fun i => ?_⟩
      fin_cases i
      · exact (mul_one _).symm
      · exact r1.trans (mul_neg_one _).symm
      · exact r2.trans (mul_neg_one _).symm
    obtain rfl : k = t * α := embed.injective (hk.trans (one_value t).symm)
    refine Set.mem_of_eq_of_mem (form t) ?_
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · intro p hp
    rw [Set.mem_singleton_iff.mp hp]
    refine Ideal.subset_span ⟨fun i => 1 * (![1, -1, -1] : Fin 3 → K) i, 1 * α, ?_, one_value 1, ?_⟩
    · refine Operators.mem_polynomialRows.mpr ⟨1, ?_⟩
      rw [MvPolynomial.coe_one, ← relation_holds]
      exact Finset.sum_congr rfl fun i _ => congrArg (· • list i) (one_mul _).symm
    · exact ((form 1).trans (by rw [map_one, one_mul])).symm

end
end CandidateI.Text.OpeningList
