import CandidateI.Sections.ThreePrime
import CandidateI.MovedPoints
import CandidateI.OnePlaceFinite
import CandidateI.Opening.Divisors
import CandidateI.Values.Contracting

/-!
# Article I, the series `F_{2,3,5}` at `2/3` and at `3/2`

`F_{2,3,5}` is the solution of `F - V_2 F - V_3 F - V_5 F = z/(1 - z)` with `F(0) = 0` (`IsF235`).

* Section 1, "What remains open": `exists_unique`, `not_rational`, `at_two_thirds`, `at_three_halves`.
* Section 16, the paragraph after Corollary 16.9: `fixed_point`, `fixed_point_opposite`.
* `two_thirds_place`: Theorem 2.1 (c) at `2/3`, for the two contracting places of `2/3`.

A `2`-adic realization is a finite place `w` of `ℚ` with `|2|_w < 1` and an embedding `φ` of the algebraic numbers in the
completed algebraic closure at `w`. The `2`-adic value is the sum of the series at `φ(2/3) = 2/3` in that field. The real value
is the sum in the given complex embedding. Which of the two values is transcendental is not known, and nothing is asserted about it.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript NumberField I4Descenso I4Contacto MvPolynomial
open I4Base.Operators (action)
open CandidateI.Values CandidateI.Thin CandidateI.Thin.Final
open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover CandidateI.Trace.Examples
open scoped Classical

namespace CandidateI.Text.SolutionF235
noncomputable section

/-- `F` is the solution `F_{2,3,5}`: `F(0) = 0` and `F - V_2 F - V_3 F - V_5 F = z/(1 - z)`. -/
def IsF235 (F : Series) : Prop :=
  PowerSeries.constantCoeff F = 0 ∧
    F - V 2 F - V 3 F - V 5 F = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹

/-- The polynomial `1 - X_2 - X_3 - X_5`. -/
def operator : MvPolynomial three K := 1 - ∑ s : three, C (1 : K) * X s

theorem operator_eq : operator = 1 - X p2 - X p3 - X p5 := by
  rw [operator, CandidateI.Trace.Cover.sum_three]
  simp only [map_one, one_mul]
  ring

theorem operator_ne_zero : operator ≠ 0 := fun h => by
  have e := congrArg constantCoeff h
  simp [operator] at e

theorem apply_operator (F : Series) : applyOp three operator F = F - V 2 F - V 3 F - V 5 F := by
  rw [operator_eq, opSub, opSub, opSub, opOne, opVar, opVar, opVar]

/-- The right-hand side is the seed `z/(1 - z) = ∑_{n ≥ 1} z^n`. -/
theorem seed_eq : PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹ = basisSeed (some Cons.labelOne) := by
  rw [Cons.basisSeed_one]
  exact CandidateI.Opening.unitSeries_eq.symm

variable {F : Series}

theorem equation (hF : IsF235 F) : applyOp three operator F = basisSeed (some Cons.labelOne) := by
  rw [apply_operator, hF.2, seed_eq]

theorem solution (hF : IsF235 F) : SolutionOn three F := by
  refine ⟨three_prime, hF.1, operator, operator_ne_zero, ?_⟩
  rw [equation hF, Cons.basisSeed_one]
  exact CandidateI.RotDiff.allowed_geom

/-- The equation has exactly one solution with `F(0) = 0`. Uses: none. -/
theorem exists_unique : ∃! F : Series, IsF235 F := by
  have unit : MvPowerSeries.constantCoeff (operator : RowRing three) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, ← constantCoeff_eq]
    simp [operator]
  have inv : (operator : RowRing three) * (operator : RowRing three)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ unit
  refine ⟨operateRow three_prime (operator : RowRing three)⁻¹ (basisSeed (some Cons.labelOne)),
    ⟨operateRow_zeroCoeff _ _ _, ?_⟩, fun G hG => ?_⟩
  · rw [← apply_operator, operateRow_polynomial_mul, inv, ← MvPolynomial.coe_one,
      operateRow_polynomial three_prime 1 (basisZero _), opOne, seed_eq]
  · exact (operateRow_from_inverse three_prime operator _ (by rw [mul_comm]; exact inv) hG.1 (equation hG)).symm

/-- **Section 1, "What remains open"**: `F_{2,3,5}` "is not rational by the divisibility criterion of Corollary 2.3": `1 - X_2 - X_3 - X_5` does
not divide `1`. Uses: none. -/
theorem not_rational (hF : IsF235 F) : F ∉ rational := by
  have e : applyOp three operator F = expression three {some Cons.labelOne} fun _ => 1 := by
    rw [equation hF, expression, Finset.sum_coe_sort ({some Cons.labelOne} : Labels)
      (fun j => applyOp three (1 : MvPolynomial three K) (basisSeed j)), Finset.sum_singleton, opOne]
  rw [scalarRational three_prime operator_ne_zero hF.1 e]
  intro div
  obtain ⟨Q, hQ⟩ := div ⟨some Cons.labelOne, Finset.mem_singleton_self _⟩
  -- the polynomial vanishes at `X_2 = 1`, `X_3 = X_5 = 0`
  have ev := congrArg (MvPolynomial.eval fun s : three => if s = p2 then (1 : K) else 0) hQ
  simp [operator_eq] at ev

theorem class_independent (hF : IsF235 F) : LinearIndependent K fun _ : Unit => cl F :=
  linearIndependent_unique_iff.mpr fun h => not_rational hF ((Submodule.Quotient.mk_eq_zero rational).mp h)

/-! ### The two places of `2/3` -/

/-- `2/3` is small in every `2`-adic realization. -/
theorem two_thirds_small (w : FinitePlace ℚ) (h2 : w 2 < 1) (φ : K →+* FiniteEvaluationField w) :
    ‖φ (2 / 3)‖ < 1 := by
  have h := norm_image (.inr w) φ (2 / 3)
  push_cast at h
  exact h.trans_lt ((twoThirds_contracts (.inr w)).mpr (Or.inr ⟨w, rfl, h2⟩))

theorem two_thirds_complex : ‖embed (2 / 3)‖ < 1 := by
  rw [map_div₀, map_ofNat, map_ofNat]
  norm_num

/-- **Theorem 2.1 (c) at `2/3`.** The contracting places of `2/3` are the real and the `2`-adic one. Hence, for the given complex embedding and
any `2`-adic realization `φ`, one of the two has this property: every finite list in `𝓕` with independent classes has
algebraically independent values at `2/3`. The choice does not depend on the list. Uses: input (a). -/
theorem two_thirds_place [ExternalInput.Evertse] (w : FinitePlace ℚ) (h2 : w 2 < 1)
    (φ : K →+* FiniteEvaluationField w) :
    (∀ (I : Type) [Fintype I], Specialization.IndependenceFor embed (2 / 3 : K) I) ∨
      ∀ (I : Type) [Fintype I], Specialization.IndependenceFor φ (2 / 3 : K) I := by
  let σ : (v : Place ℚ) → K →+* evaluationField v := fun v =>
    match v with
    | .inl _ => embed
    | .inr u => if h : u = w then h ▸ φ else (evaluationEmbedding (.inr u : Place ℚ) (algebraMap ℚ K)).choose
  have at_w : σ (.inr w) = φ := dite_eq_left rfl
  have cast : algebraMap ℚ K (2 / 3) = 2 / 3 := by rw [map_div₀, map_ofNat, map_ofNat]
  obtain ⟨v, lt, ind⟩ := CandidateI.OnePlace.commonPlace defaultPlaceRealization (algebraMap ℚ K) (2 / 3)
    (by norm_num) (.inl (Classical.arbitrary (InfinitePlace ℚ))) ((twoThirds_contracts _).mpr (Or.inl ⟨_, rfl⟩)) σ
    (fun _ => Subsingleton.elim _ _) auxiliarySupply
  rw [cast] at ind
  rcases (twoThirds_contracts v).mp lt with ⟨u, rfl⟩ | ⟨u, rfl, hu⟩
  · exact Or.inl fun I _ => ind I
  · obtain rfl : u = w :=
      CandidateI.Orbits.SingleOrbit.place_eq Nat.prime_two u w (by exact_mod_cast hu) (by exact_mod_cast h2)
    rw [at_w] at ind
    exact Or.inr fun I _ => ind I

/-- **Section 1, "What remains open"**: "At `2/3`, Theorem 2.1 (c) gives transcendence of at least one of the real and `2`-adic sums." Also the last
sentence but one of the paragraph after Corollary 16.9. Both series converge absolutely. Uses: input (a). -/
theorem at_two_thirds [ExternalInput.Evertse] (hF : IsF235 F) (w : FinitePlace ℚ) (h2 : w 2 < 1)
    (φ : K →+* FiniteEvaluationField w) :
    let y : ℂ := ∑' n, embed (PowerSeries.coeff n F) * embed (2 / 3) ^ n
    let y₂ : FiniteEvaluationField w := ∑' n, φ (PowerSeries.coeff n F) * φ (2 / 3) ^ n
    Absolute embed (embed (2 / 3)) F y ∧ Absolute φ (φ (2 / 3)) F y₂ ∧
      (Transcendental K y ∨ (let _ := φ.toAlgebra; Transcendental K y₂)) := by
  intro y y₂
  refine ⟨CandidateI.Places.absolute three_prime (fun _ : Unit => solution hF) embed two_thirds_complex (),
    CandidateI.Places.absolute three_prime (fun _ : Unit => solution hF) φ (two_thirds_small w h2 φ) (), ?_⟩
  have mem (_ : Unit) : F ∈ I4Descenso.operatorSeries := ⟨three, solution hF⟩
  rcases two_thirds_place w h2 φ with h | h
  · left
    have ai := h Unit (fun _ => F) mem (class_independent hF)
    exact algebraicIndependent_unique_type_iff.mp ai
  · right
    intro _
    have ai := h Unit (fun _ => F) mem (class_independent hF)
    exact algebraicIndependent_unique_type_iff.mp ai

/-! ### The place of `3/2` -/

/-- **Section 1, "What remains open"**: "At `3/2` the only contracting place is `3`-adic, so the sum there is transcendental (Corollary 17.3)." The
first clause says that a place `v` of `ℚ` contracts `3/2` if and only if it is `3`-adic; the second, that in every `3`-adic realization the series
converges absolutely at `3/2` and its sum is transcendental. Uses: input (a), for the second clause. -/
theorem at_three_halves [ExternalInput.Evertse] (hF : IsF235 F) :
    (∀ v : Place ℚ, mag v (3 / 2) < 1 ↔ ∃ w : FinitePlace ℚ, v = .inr w ∧ w 3 < 1) ∧
    ∀ w : FinitePlace ℚ, w 3 < 1 → ∀ φ : K →+* FiniteEvaluationField w,
      let y : FiniteEvaluationField w := ∑' n, φ (PowerSeries.coeff n F) * φ (3 / 2) ^ n
      Absolute φ (φ (3 / 2)) F y ∧ (let _ := φ.toAlgebra; Transcendental K y) := by
  refine ⟨threeHalves_contracts, fun w h3 φ => ?_⟩
  intro y
  -- the symbol of `F`
  have eq : F = basisSeed (some Cons.labelOne) + V 2 F + V 3 F + V 5 F := by
    rw [← seed_eq, ← hF.2]
    ring
  obtain ⟨act, reg, -⟩ := simplex_traces (some Cons.labelOne) hF.1 eq
  obtain ⟨x, abs, -, ker⟩ := CandidateI.Orbits.SingleOrbit.threeHalves w h3 φ three three_prime _ Unit _ reg
  have abs' : Absolute φ (φ (3 / 2)) F (x ()) := by
    have h := abs ()
    rwa [← act] at h
  have sum : y = x () := abs'.1.tsum_eq
  rw [sum]
  refine ⟨abs', ?_⟩
  intro _
  have li : LinearIndependent K
      (cl ∘ fun _ : Unit => action three_prime (column (some Cons.labelOne) (fun _ : Unit => geo (axes ![p2, p3, p5])) ())) := by
    rw [← act]
    exact class_independent hF
  have bot := ker.trans ((congrArg Ideal.span (idealForms_eq three_prime _ reg (3 / 2))).trans
    (CandidateI.Powers.span_generators_eq_bot (3 / 2) li))
  exact algebraicIndependent_unique_type_iff.mp (algebraicIndependent_iff_ker_eq_bot.mpr bot)

/-! ### Section 16: points fixed by every automorphism -/

/-- **After Corollary 16.9**: "At a point fixed by every continuous automorphism, such as `2/3` in the real or the `2`-adic realization, parts
(1)-(3) of Corollary 16.8 give nothing": their hypotheses fail at `2/3`.
(1) An endomorphism `σ` of a field that contains `K` with `σ(2/3) = ξ · 2/3` has `ξ = 1`.
(2) If `2/3 = c ζ` with `c ∈ ℚ` and `ζ` a root of unity, then `ζ = ±1`.
(3) The quotient of the complex conjugate of `2/3` by `2/3` is `1`.
Uses: none. Difference: in (1) `σ` need not be continuous, and the field is any extension of `K`. -/
theorem fixed_point :
    (∀ (E : Type) [Field E] (φ : K →+* E) (σ : E →+* E) (ξ : E), σ (φ (2 / 3)) = ξ * φ (2 / 3) → ξ = 1) ∧
    (∀ (c : ℚ) (ζ : K) (N : ℕ), 0 < N → ζ ^ N = 1 → (c : K) * ζ = 2 / 3 → ζ = 1 ∨ ζ = -1) ∧
    starRingEnd ℂ (embed (2 / 3)) / embed (2 / 3) = 1 := by
  refine ⟨fun E _ φ σ ξ h => ?_, fun c ζ N N0 root eq => ?_, ?_⟩
  · have fix : σ (φ (2 / 3)) = φ (2 / 3) := by simp only [map_div₀, map_ofNat]
    have nz : φ (2 / 3) ≠ 0 := (map_ne_zero φ).mpr (by norm_num)
    rw [fix] at h
    exact (mul_right_cancel₀ nz ((one_mul _).trans h)).symm
  · have c0 : (c : K) ≠ 0 := by
      intro h
      rw [h, zero_mul] at eq
      norm_num at eq
    have rat : ζ = ((2 / 3 / c : ℚ) : K) := by
      push_cast
      rw [← eq]
      exact (mul_div_cancel_left₀ ζ c0).symm
    rw [rat] at root ⊢
    have root' : (2 / 3 / c : ℚ) ^ N = 1 := by exact_mod_cast root
    rcases (pow_eq_one_iff_of_ne_zero N0.ne').mp root' with h | ⟨h, -⟩
    · left
      rw [h, Rat.cast_one]
    · right
      rw [h, Rat.cast_neg, Rat.cast_one]
  · simp only [map_div₀, map_ofNat]
    norm_num

/-- **After Corollary 16.9**: "In each realization part (4) shows only that `F_{2,3,5}(2/3)` and `F_{2,3,5}(-2/3)` are not both algebraic." First in
the complex embedding, then in any `2`-adic realization. Uses: none. -/
theorem fixed_point_opposite (hF : IsF235 F) :
    ¬ (IsAlgebraic K (∑' n, embed (PowerSeries.coeff n F) * embed (2 / 3) ^ n) ∧
      IsAlgebraic K (∑' n, embed (PowerSeries.coeff n F) * embed (-(2 / 3)) ^ n)) ∧
    ∀ w : FinitePlace ℚ, w 2 < 1 → ∀ φ : K →+* FiniteEvaluationField w, let _ := φ.toAlgebra
      ¬ (IsAlgebraic K (∑' n, φ (PowerSeries.coeff n F) * φ (2 / 3) ^ n) ∧
        IsAlgebraic K (∑' n, φ (PowerSeries.coeff n F) * φ (-(2 / 3)) ^ n)) := by
  have comb : CandidateI.Moved.comb (fun _ : Unit => (1 : K)) (fun _ => 0) (fun _ => F) = F := by
    ext n
    simp [CandidateI.Moved.comb, coeffEuler, eulerLet]
  have part (v : Place ℚ) (φ : K →+* evaluationField v) (lt : ‖φ (2 / 3)‖ < 1) :
      letI := φ.toAlgebra
      ¬ (IsAlgebraic K (values51 φ (2 / 3) (fun _ : Unit => F) ()) ∧
        IsAlgebraic K (values51 φ (-(2 / 3)) (fun _ : Unit => F) ())) := by
    have h := CandidateI.MovedPoints.movedpoints_four three_prime p2 p3 p5 three_cases rfl (by simp) (ι := Unit)
      (fun _ => 1) (fun _ => 0) (fun _ => one_pos) (Function.injective_of_subsingleton _) (fun _ => F) (fun _ => hF.1)
      (fun _ => by
        rw [pow_one]
        exact (equation hF).trans Cons.basisSeed_one)
      (fun _ => 1) ⟨(), one_ne_zero⟩ v φ (α := 2 / 3) (by norm_num) lt
    rwa [comb] at h
  exact ⟨part (.inl (Classical.arbitrary (InfinitePlace ℚ))) embed two_thirds_complex,
    fun w h2 φ => part (.inr w) φ (two_thirds_small w h2 φ)⟩

end
end CandidateI.Text.SolutionF235
