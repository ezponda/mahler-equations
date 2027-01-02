import CandidateI.Principal
import CandidateI.Trace.Examples
import CandidateI.FourExamples
import CandidateI.Opening.PascalPlaces
import CandidateI.Text.SolutionF235

/-!
# Article I, Section 1, "What remains open": the solution `F̃`

`F̃ - V_2 F̃ - V_6 F̃ - V_10 F̃ = z/(1 - z)`, `F̃(0) = 0`.

* `exists_unique`: the equation has exactly one solution.
* `support`: every supported dilation is `s = 2^k 3^b 5^c` with `b + c ≤ k`.
* `large_power_of_two`: then `ν_2(s) log 2 ≥ (log 2/log 10) log s`.
* `not_rational`: `1 - X_2 - X_2X_3 - X_2X_5` does not divide `1`.
* `transcendental`: `F̃(α)` is transcendental, by Theorem 2.8 (ii) with `p = 2`; the article has `α = 2/3`.
* `at_places`: the bound of Theorem 8.1 at every contracting place.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Contacto
open I4Descenso (Place evaluationField)
open I4Base.Operators (action)
open CandidateI CandidateI.Thin CandidateI.Thin.Final
open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover
open scoped Classical

namespace CandidateI.Text.SolutionFTilde
noncomputable section

/-- `F` is the solution `F̃`: `F(0) = 0` and `F - V_2 F - V_6 F - V_10 F = z/(1 - z)`. -/
def IsFTilde (F : Series) : Prop :=
  PowerSeries.constantCoeff F = 0 ∧ F - V 2 F - V 6 F - V 10 F = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹

/-- The exponent vectors of `X_2`, `X_2X_3`, `X_2X_5`. -/
def steps : Fin 3 → three →₀ ℕ :=
  ![Finsupp.single p2 1, Finsupp.single p2 1 + Finsupp.single p3 1, Finsupp.single p2 1 + Finsupp.single p5 1]

theorem steps_ne (k : Fin 3) : steps k ≠ 0 := by
  intro h
  have e := DFunLike.congr_fun h p2
  fin_cases k <;> simp [steps] at e

theorem steps_index (k : Fin 3) : index three (steps k) = ![2, 6, 10] k := by
  fin_cases k <;> simp [steps, indexAdd, CandidateI.Trace.Cones.index_single]

/-- The polynomial `1 - X_2 - X_2X_3 - X_2X_5`. -/
def operator : MvPolynomial three K := 1 - X p2 - X p2 * X p3 - X p2 * X p5

/-- The list that consists of the symbol `1/(1 - X_2 - X_2X_3 - X_2X_5)` at the seed `z/(1 - z)`. -/
def list : Unit → (({some Cons.labelOne} : Labels) : Type) → RowRing three :=
  column (some Cons.labelOne) fun _ : Unit => ((operator : MvPolynomial three K) : RowRing three)⁻¹

theorem list_eq : list = column (some Cons.labelOne) fun _ : Unit => geo steps := by
  have e : ((operator : MvPolynomial three K) : RowRing three) = 1 - ∑ k, MvPowerSeries.monomial (steps k) (1 : K) := by
    have f : operator = 1 - ∑ k, monomial (steps k) (1 : K) := by
      rw [Fin.sum_univ_three]
      change _ = 1 - (monomial (Finsupp.single p2 1) 1 + monomial (Finsupp.single p2 1 + Finsupp.single p3 1) 1 + monomial (Finsupp.single p2 1 + Finsupp.single p5 1) 1)
      rw [← FourExamples.XX p2 p3, ← FourExamples.XX p2 p5, operator]
      change _ = 1 - (X p2 + X p2 * X p3 + X p2 * X p5)
      ring
    rw [f, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one, map_sum]
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun k _ => MvPolynomial.coe_monomial _ _)
  rw [list, e]
  rfl

theorem list_regular (i : Unit) (j : (({some Cons.labelOne} : Labels) : Type)) : RegularOperator three (list i j) := by
  rw [list_eq]
  exact geo_regular steps_ne

variable {F : Series}

/-- `F̃` has this symbol. -/
theorem symbol (hF : IsFTilde F) : F = action three_prime (list ()) := by
  rw [list_eq]
  refine action_geo three_prime _ steps_ne hF.1 ?_
  rw [Fin.sum_univ_three, steps_index, steps_index, steps_index, ← CandidateI.Text.SolutionF235.seed_eq, ← hF.2]
  change F = F - V 2 F - V 6 F - V 10 F + (V 2 F + V 6 F + V 10 F)
  ring

theorem apply_operator (f : Series) : applyOp three operator f = f - V 2 f - V 6 f - V 10 f := by
  have two : ((p2 : three) : ℕ) = 2 := rfl
  have six : index three (Finsupp.single p2 1 + Finsupp.single p3 1) = 6 := steps_index 1
  have ten : index three (Finsupp.single p2 1 + Finsupp.single p5 1) = 10 := steps_index 2
  rw [operator, FourExamples.XX p2 p3, FourExamples.XX p2 p5, opSub, opSub, opSub, opOne, opVar, opMonomial, opMonomial, two, six, ten]

theorem inverse : ((operator : MvPolynomial three K) : RowRing three) * ((operator : MvPolynomial three K) : RowRing three)⁻¹ = 1 := by
  refine MvPowerSeries.mul_inv_cancel _ ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, ← constantCoeff_eq]
  simp [operator]

theorem apply_symbol : applyOp three operator (action three_prime (list ())) = expression three {some Cons.labelOne} fun _ => 1 :=
  I4Base.Operators.action_clear three_prime (list ()) operator (fun _ => 1) fun _ => inverse.trans MvPolynomial.coe_one.symm

theorem expression_one : expression three {some Cons.labelOne} (fun _ => 1) = basisSeed (some Cons.labelOne) := by
  rw [expression, Finset.sum_coe_sort ({some Cons.labelOne} : Labels) (fun j => applyOp three (1 : MvPolynomial three K) (basisSeed j)),
    Finset.sum_singleton, opOne]

/-- The equation has exactly one solution with `F(0) = 0`. Uses: none. -/
theorem exists_unique : ∃! F : Series, IsFTilde F := by
  refine ⟨action three_prime (list ()), ⟨I4Base.Operators.action_zero three_prime _, ?_⟩, fun G hG => symbol hG⟩
  rw [← apply_operator, apply_symbol, expression_one, CandidateI.Text.SolutionF235.seed_eq]

/-- **Section 1, "What remains open"**: "every supported dilation is `s = 2^k 3^b 5^c` with `b + c ≤ k`", and all these occur. Uses: none. -/
theorem support : listSupport list = {s | ∃ k b c : ℕ, b + c ≤ k ∧ s = 2 ^ k * 3 ^ b * 5 ^ c} := by
  rw [list_eq, geo_list three_prime _ steps_ne]
  ext s
  simp only [Fin.prod_univ_three, steps_index, Set.mem_ofPred_eq]
  have e (x b c : ℕ) : (2 : ℕ) ^ x * 6 ^ b * 10 ^ c = 2 ^ (x + b + c) * 3 ^ b * 5 ^ c := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, show (10 : ℕ) = 2 * 5 from rfl, mul_pow, mul_pow]
    ring
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n 0 + n 1 + n 2, n 1, n 2, by omega, e _ _ _⟩
  · rintro ⟨k, b, c, le, rfl⟩
    refine ⟨![k - (b + c), b, c], ?_⟩
    change _ = 2 ^ (k - (b + c)) * 6 ^ b * 10 ^ c
    rw [e, show k - (b + c) + b + c = k by omega]

/-- **Section 1, "What remains open"**: "so `ν_2(s) log 2 ≥ (log 2/log 10) log s`" for every supported dilation `s`. Uses: none. -/
theorem large_power_of_two {s : ℕ} (hs : s ∈ listSupport list) :
    Real.log 2 / Real.log 10 * Real.log s ≤ (s.factorization 2 : ℝ) * Real.log 2 := by
  rw [support] at hs
  obtain ⟨k, b, c, le, rfl⟩ := hs
  have two : (2 ^ k * 3 ^ b * 5 ^ c : ℕ).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization, Nat.prime_five.factorization]
    simp
  rw [two]
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have l10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have n10 := l10.ne'
  have bound : (2 ^ k * 3 ^ b * 5 ^ c : ℕ) ≤ 10 ^ k := by
    calc 2 ^ k * 3 ^ b * 5 ^ c ≤ 2 ^ k * 5 ^ b * 5 ^ c :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) b))
      _ = 2 ^ k * 5 ^ (b + c) := by rw [mul_assoc, ← pow_add]
      _ ≤ 2 ^ k * 5 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) le)
      _ = 10 ^ k := (Nat.mul_pow 2 5 k).symm
  have h : Real.log (2 ^ k * 3 ^ b * 5 ^ c : ℕ) ≤ k * Real.log 10 := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast bound
  calc Real.log 2 / Real.log 10 * Real.log (2 ^ k * 3 ^ b * 5 ^ c : ℕ) ≤ Real.log 2 / Real.log 10 * (k * Real.log 10) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = k * Real.log 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff n10]
      ring

/-- **Section 1, "What remains open"**: "The denominator `1 - X_2 - X_2X_3 - X_2X_5` does not divide the seed numerator `1`, so `F̃` is not rational." Uses: none. -/
theorem not_rational (hF : IsFTilde F) : ¬ operator ∣ 1 ∧ F ∉ rational := by
  have unit : constantCoeff operator = 1 := by simp [operator]
  have nz : operator ≠ 0 := fun h => by
    rw [h, map_zero] at unit
    exact zero_ne_one unit
  have div : ¬ operator ∣ 1 := by
    rintro ⟨Q, hQ⟩
    -- the polynomial vanishes at `X_2 = 1`, `X_3 = X_5 = 0`
    have ev := congrArg (MvPolynomial.eval fun s : three => if s = p2 then (1 : K) else 0) hQ
    simp [operator] at ev
  refine ⟨div, fun rat => div ?_⟩
  have e : applyOp three operator F = expression three {some Cons.labelOne} fun _ => 1 := by
    have h := apply_symbol
    rwa [← symbol hF] at h
  exact (scalarRational three_prime nz hF.1 e).mp rat ⟨some Cons.labelOne, Finset.mem_singleton_self _⟩

theorem class_independent (hF : IsFTilde F) : LinearIndependent K (cl ∘ fun _ : Unit => F) :=
  linearIndependent_unique_iff.mpr fun h => (not_rational hF).2 ((Submodule.Quotient.mk_eq_zero rational).mp h)

/-- **Section 1, "What remains open"**: "Theorem 2.8 (ii) with `p = 2` now gives transcendence of `F̃(2/3)`." The value is the real sum, in the given complex
embedding. The support condition (ii) holds with `c = log 2/log 10`, so the theorem gives the transcendence of `F̃(α)` at every algebraic `α` with `0 < |α| < 1`.
Uses: none. -/
theorem transcendental (hF : IsFTilde F) {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let y : ℂ := ∑' n, embed (PowerSeries.coeff n F) * embed α ^ n
    Absolute embed (embed α) F y ∧ Transcendental K y := by
  intro y
  obtain ⟨x, abs, -, ker⟩ := CandidateI.Principal.theorem_2_8 three_prime list list_regular 2 3 (by simp) (by simp) (by norm_num)
    (Real.log 2 / Real.log 10) 1 (div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))) le_rfl (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun s hs => Or.inr (Or.inl (by
      have h := large_power_of_two hs
      push_cast
      linarith))) α nz lt
  have abs' : Absolute embed (embed α) F (x ()) := by
    have h := abs ()
    rwa [← symbol hF] at h
  have sum : y = x () := abs'.1.tsum_eq
  have li : LinearIndependent K (cl ∘ fun i => action three_prime (list i)) := by
    have e : (fun i => action three_prime (list i)) = fun _ : Unit => F := funext fun _ => (symbol hF).symm
    rw [e]
    exact class_independent hF
  have bot := ker.trans ((congrArg Ideal.span (idealForms_eq three_prime list list_regular α)).trans (Powers.span_generators_eq_bot α li))
  rw [sum]
  exact ⟨abs', algebraicIndependent_unique_type_iff.mp (algebraicIndependent_iff_ker_eq_bot.mpr bot)⟩

/-- **Section 1, "What remains open"**: "This gives a direct proof of a quantitative bound at the prescribed place (Section 8)." Let `v` be a place of a number field and `φ` an embedding of `K` with
`0 < |φ(α)| < 1`. The series converges absolutely at `φ(α)`, the sum is transcendental, and the lower bound of Theorem 8.1 for the face condition holds (`FaceLocalBound`). At `α = 2/3` this covers the
real and the `2`-adic place. Uses: none. -/
theorem at_places (hF : IsFTilde F) {α : K} (nz : α ≠ 0) {E : Type} [Field E] [NumberField E] (v : Place E) (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    Absolute φ (φ α) F (values51 φ α (fun _ : Unit => F) ()) ∧ (let _ := φ.toAlgebra; Transcendental K (values51 φ α (fun _ : Unit => F) ())) ∧
      Angles.FaceLocalBound φ (fun _ : Unit => F) α := by
  obtain ⟨abs, bound⟩ := FacePrinted.faceLocal_printed (f := fun _ : Unit => F) three_prime v φ nz lt list list_regular (fun _ => symbol hF) (p := 2) (q := 3) (by simp) (by simp)
    (by norm_num) (c := Real.log 2 / Real.log 10) (C := 1) (div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))) le_rfl (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun s hs => Or.inr (Or.inl (by
      have h := large_power_of_two ((PrincipalNotation.support_mem list s).mp hs)
      push_cast
      linarith)))
  refine ⟨abs (), ?_, bound⟩
  intro _
  exact algebraicIndependent_unique_type_iff.mp (CandidateI.Opening.independent_of_classes bound.1 (class_independent hF))

end
end CandidateI.Text.SolutionFTilde
