import CandidateI.Text.SolutionF235
import CandidateI.Text.FullSimplex
import CandidateI.Text.SparseExample
import ArticleOne.I4BaseMod

/-!
# Article I, Section 17: the operator `1/(1 - X_2 - X_3 - X_5)` at the seeds `z` and `z/(1 - z)`

"The distinction between two seeds can already be seen in the operator `(1-X_2-X_3-X_5)^{-1}`. On `ι(z) = z` it gives `G_{2,3,5}`, covered by Theorem 14.1. On `Θ_{0,1}(z) = z/(1-z)` it gives
the series `F_{2,3,5}` [...]. The two lists have the same support. For the seed `ι` the Taylor coefficients are supported on the dilations themselves [...]. Each dilation `d` is coprime to the
modulus `m` of Lemma 14.2, so its multiples `kd` run through every residue class. Sparsity of the dilations alone gives no corresponding bound on the number of occupied Taylor residues."

* `two_seeds`: the two series, the support of the two lists, and the coefficients for `ι`; `value_transcendental`: the value for `ι`.
* `multiples_all_residues`, `occupied_residues`: the residues.

That the value `F_{2,3,5}(2/3)` is not decided by the article is not a mathematical assertion and has no formal counterpart.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto MvPolynomial
open I4Base.Operators (action)
open CandidateI CandidateI.Thin CandidateI.Thin.Final CandidateI.Trace.Cover
open CandidateI.Text.FullSimplex (symbol denominator)
open scoped Classical

namespace CandidateI.Text.TwoSeeds
noncomputable section

/-- The operator `1/(1 - X_2 - X_3 - X_5)`. -/
def operator : RowRing three := ((1 - X p2 - X p3 - X p5 : MvPolynomial three K) : RowRing three)⁻¹

theorem operator_eq : operator = (denominator three : RowRing three)⁻¹ := by
  have e : (1 - X p2 - X p3 - X p5 : MvPolynomial three K) = denominator three := by
    rw [denominator, CandidateI.Trace.Cover.sum_three]
    ring
  rw [operator, e]

/-- The list that consists of `1/(1 - X_2 - X_3 - X_5)` at the seed `Θ`. -/
def list (Θ : Option Label) : Unit → (({Θ} : Labels) : Type) → RowRing three := fun _ _ => operator

theorem list_eq (Θ : Option Label) : list Θ = symbol three Θ := by
  funext i j
  exact operator_eq

/-- **Section 17, the two seeds.** Let `B = 1/(1 - X_2 - X_3 - X_5)`, and let `G_{2,3,5}` be the generating series of the numbers of ordered factorizations into elements of `{2, 3, 5}`.
(1) At the seed `ι(z) = z` the operator `B` gives `G_{2,3,5}`, with `G - V_2 G - V_3 G - V_5 G = z`.
(2) At the seed `z/(1 - z)` it gives `F_{2,3,5}`, the solution of `F - V_2 F - V_3 F - V_5 F = z/(1 - z)` with `F(0) = 0`.
(3) The two lists have the same support, all `2^a 3^b 5^c`, and the same limiting support, the whole simplex.
(4) At `ι` the coefficient of `z^{2^a 3^b 5^c}` is the coefficient of `X^{(a,b,c)}` in `B`, and the other coefficients are zero.
The value `G_{2,3,5}(2/3)` is `value_transcendental`. Uses: none. -/
theorem two_seeds {F : Series} (hF : CandidateI.Text.SolutionF235.IsF235 F) :
    let G : Series := Opening.orderedSeries three
    (operateRow three_prime operator PowerSeries.X = G ∧ G - V 2 G - V 3 G - V 5 G = PowerSeries.X) ∧
    operateRow three_prime operator (PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹) = F ∧
    (listSupport (list none) = Set.range (index three) ∧ listSupport (list (some Cons.labelOne)) = Set.range (index three) ∧
      limitingSupport (list none) = Fam.simplex three ∧ limitingSupport (list (some Cons.labelOne)) = Fam.simplex three) ∧
    ((∀ a : three →₀ ℕ, PowerSeries.coeff (index three a) G = MvPowerSeries.coeff a operator) ∧
      ∀ n ∉ Set.range (index three), PowerSeries.coeff n G = 0) := by
  intro G
  have onIota : operateRow three_prime operator PowerSeries.X = G := by
    rw [operator_eq, ← I4Base.SeedBox.impulseSeed_eq_X]
    exact (CandidateI.Text.FullSimplex.action_column three_prime none _).symm.trans (CandidateI.Text.FullSimplex.ordered_symbol three_prime).symm
  have apply (Θ : Series) (zero : PowerSeries.constantCoeff Θ = 0) :
      (operateRow three_prime operator Θ) - V 2 (operateRow three_prime operator Θ) - V 3 (operateRow three_prime operator Θ) - V 5 (operateRow three_prime operator Θ) = Θ := by
    have unit : MvPowerSeries.constantCoeff (CandidateI.Text.SolutionF235.operator : RowRing three) ≠ 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, ← constantCoeff_eq]
      simp [CandidateI.Text.SolutionF235.operator]
    have inv : (CandidateI.Text.SolutionF235.operator : RowRing three) * operator = 1 := by
      rw [operator, ← CandidateI.Text.SolutionF235.operator_eq]
      exact MvPowerSeries.mul_inv_cancel _ unit
    rw [← CandidateI.Text.SolutionF235.apply_operator, operateRow_polynomial_mul, inv, ← MvPolynomial.coe_one, operateRow_polynomial three_prime 1 zero, opOne]
  have support (Θ : Option Label) : listSupport (list Θ) = Set.range (index three) := by
    rw [list_eq]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, _, a, _, rfl⟩
      exact ⟨a, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact CandidateI.Text.FullSimplex.mem_support three_prime Θ a
  have coeffs (a : three →₀ ℕ) : PowerSeries.coeff (index three a) G = MvPowerSeries.coeff a operator := by
    rw [← onIota]
    exact PascalMultinomial.coeff_operateRow_X three_prime operator a
  refine ⟨⟨onIota, ?_⟩, ?_, ⟨support none, support _, ?_, ?_⟩, ⟨coeffs, fun n hn => ?_⟩⟩
  · rw [← onIota]
    exact apply _ PowerSeries.constantCoeff_X
  · refine (CandidateI.Text.SolutionF235.exists_unique.unique ⟨operateRow_zeroCoeff _ _ _, ?_⟩ hF)
    refine apply _ ?_
    rw [CandidateI.Text.SolutionF235.seed_eq]
    exact basisZero _
  · rw [list_eq]
    exact CandidateI.Text.FullSimplex.limiting three_prime none
  · rw [list_eq]
    exact CandidateI.Text.FullSimplex.limiting three_prime _
  · rw [← onIota]
    exact PascalMultinomial.coeff_operateRow_X_zero three_prime operator hn

/-- **Section 17**, "covered by Theorem 14.1": `G_{2,3,5}(2/3)` is transcendental. Uses: input (b). -/
theorem value_transcendental [ExternalInput.Logarithms] :
    Transcendental K (∑' n, embed (PowerSeries.coeff n (Opening.orderedSeries three)) * embed (2 / 3) ^ n) := by
  have onIota : operateRow three_prime operator PowerSeries.X = Opening.orderedSeries three := by
    rw [operator_eq, ← I4Base.SeedBox.impulseSeed_eq_X]
    exact (CandidateI.Text.FullSimplex.action_column three_prime none _).symm.trans (CandidateI.Text.FullSimplex.ordered_symbol three_prime).symm
  have den : ((1 - ∑ p : three, (X p : MvPolynomial three K) : MvPolynomial three K) : RowRing three) * operator = 1 := by
    rw [operator_eq]
    exact CandidateI.Text.FullSimplex.inverse
  obtain ⟨reg, class_ne⟩ := Sections.pascal_class ⟨2, p2.2⟩ den
  have val := CandidateI.Text.SparseExample.value_eq three_prime reg CandidateI.Text.SolutionF235.two_thirds_complex
  rw [onIota] at val
  have sum : ∑' n, embed (PowerSeries.coeff n (Opening.orderedSeries three)) * embed (2 / 3) ^ n = _ := val.1.tsum_eq
  rw [sum]
  exact CandidateI.Text.SparseExample.value_transcendental three_prime reg class_ne (2 / 3) (by norm_num) CandidateI.Text.SolutionF235.two_thirds_complex

/-! ### Residues -/

/-- "Each dilation `d` is coprime to the modulus `m` of Lemma 14.2, so its multiples `kd` run through every residue class." `Good S p M ε m` is the conclusion of Lemma 14.2 for the modulus `m`.
Uses: none. -/
theorem multiples_all_residues {S : Alphabet} {p m : ℕ} {M ε : ℝ} (good : Moduli.Good S p M ε m) (a : S →₀ ℕ) :
    (index S a).Coprime m ∧ ∀ r : ZMod m, ∃ k : ℕ, 0 < k ∧ ((k * index S a : ℕ) : ZMod m) = r := by
  have cop : (index S a).Coprime m := by
    rw [index]
    exact Nat.Coprime.prod_left fun q _ => Nat.Coprime.pow_left _ (good.coprime q q.2)
  refine ⟨cop, fun r => ?_⟩
  have : NeZero m := ⟨good.pos.ne'⟩
  refine ⟨(r * ((ZMod.unitOfCoprime _ cop)⁻¹ : (ZMod m)ˣ)).val + m, Nat.add_pos_right _ good.pos, ?_⟩
  rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, mul_assoc, ← ZMod.coe_unitOfCoprime _ cop, Units.inv_mul, mul_one]

/-- All coefficients of `F_{2,3,5}` from `z` on are positive integers. -/
theorem coefficient {F : Series} (hF : CandidateI.Text.SolutionF235.IsF235 F) : ∀ n : ℕ, 0 < n → ∃ c : ℕ, 0 < c ∧ PowerSeries.coeff n F = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos
    have step (d : ℕ) (hd : 1 < d) : ∃ c : ℕ, PowerSeries.coeff n (V d F) = c := by
      rw [V, PowerSeries.coeff_mk]
      split
      · rename_i h
        obtain ⟨c, -, hc⟩ := ih (n / d) (Nat.div_lt_self pos hd) (Nat.div_pos (Nat.le_of_dvd pos h) (by omega))
        exact ⟨c, hc⟩
      · exact ⟨0, Nat.cast_zero.symm⟩
    obtain ⟨c2, h2⟩ := step 2 (by norm_num)
    obtain ⟨c3, h3⟩ := step 3 (by norm_num)
    obtain ⟨c5, h5⟩ := step 5 (by norm_num)
    refine ⟨1 + c2 + c3 + c5, by omega, ?_⟩
    have seed : PowerSeries.coeff n (PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹) = 1 := by
      rw [CandidateI.Text.SolutionF235.seed_eq, Cons.basisSeed_one, PowerSeries.coeff_mk, ite_eq_right pos.ne']
    have e := congrArg (PowerSeries.coeff n) hF.2
    rw [map_sub, map_sub, map_sub, h2, h3, h5, seed] at e
    push_cast
    linear_combination e

/-- "Sparsity of the dilations alone gives no corresponding bound on the number of occupied Taylor residues." Let `m` be a modulus of Lemma 14.2 for `{2, 3, 5}`, and `b` the exponent of `(ℤ/mℤ)^×`.
The exponents of the nonzero terms of `G_{2,3,5}` occupy at most `b³` residue classes modulo `m`; those of `F_{2,3,5}` occupy all `m` classes. Uses: none. -/
theorem occupied_residues {F : Series} (hF : CandidateI.Text.SolutionF235.IsF235 F) {p m : ℕ} {M ε : ℝ} (good : Moduli.Good three p M ε m) :
    (∃ R : Finset (ZMod m), R.card ≤ Moduli.period m ^ 3 ∧ ∀ n, PowerSeries.coeff n (Opening.orderedSeries three) ≠ 0 → (n : ZMod m) ∈ R) ∧
    ∀ r : ZMod m, ∃ n : ℕ, PowerSeries.coeff n F ≠ 0 ∧ (n : ZMod m) = r := by
  constructor
  · obtain ⟨R, card, mem⟩ := good.residues
    refine ⟨R, card, fun n hn => ?_⟩
    obtain ⟨a, rfl⟩ : n ∈ Set.range (index three) := by
      by_contra out
      exact hn ((two_seeds hF).2.2.2.2 n out)
    exact mem a
  · intro r
    obtain ⟨k, pos, hk⟩ := (multiples_all_residues good 0).2 r
    have one : index three 0 = 1 := by simp [index]
    rw [one, mul_one] at hk
    obtain ⟨c, c0, hc⟩ := coefficient hF k pos
    exact ⟨k, by rw [hc]; exact Nat.cast_ne_zero.mpr c0.ne', hk⟩

end
end CandidateI.Text.TwoSeeds
