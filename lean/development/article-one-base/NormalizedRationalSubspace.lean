import RationalProjectiveHeight
import ReciprocalFromBoundedNormals

/-! The adapter from the normalized, effective rational subspace
theorem to the primitive hyperplane bound used by the window argument. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

noncomputable def normalizedRationalFormsProduct {n : ℕ} (S : Alphabet)
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (b : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (x : Fin n → ℤ) : ℝ :=
  (∏ i : Fin n, |(a (fun j => (x j : ℚ)) i : ℝ)| / placeMaximum (none : SelectedPlace S) univ x) *
    ∏ p : S, ∏ i : Fin n,
      (padicNorm p.val (b p (fun j => (x j : ℚ)) i) : ℝ) / placeMaximum (some p) univ x

theorem normalizedRationalFormsProduct_eq {n : ℕ} (S : Alphabet) (hs : PrimeSet S)
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (b : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (x : Fin n → ℤ)
    (primitive : ∀ k : ℕ, (∀ i, k ∣ (x i).natAbs) → k = 1) :
    normalizedRationalFormsProduct S a b x =
      rationalFormsProduct S a b x / (minimalTupleHeight x : ℝ)^n := by
  unfold normalizedRationalFormsProduct rationalFormsProduct
  rw [placeMaximum_infinite]
  simp only [minimalTupleHeight, primitiveFinitePlaceMaximum hs _ x primitive, div_one,
    prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_mul_eq_mul_div]

/-- The arithmetic input in its normalized form over the rationals.
For each fixed frame and denominator of the exponent margin, the
effective theorem supplies two real constants independent of the point.
The vector on the right is a rational normal in projective height. -/
def NormalizedRationalSubspaceTheorem : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (S : Alphabet), PrimeSet S →
    ∀ (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
      (b : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (t : ℕ),
      ∃ (cutoff bound : ℝ), ∀ x : Fin n → ℤ, x ≠ 0 →
        (∀ k : ℕ, (∀ i, k ∣ (x i).natAbs) → k = 1) →
        cutoff < Real.log (rationalProjectiveHeight (fun i => (x i : ℚ)) : ℝ) →
        normalizedRationalFormsProduct S a b x ≤ Real.exp
          (-((n : ℝ) + 1 / ((t : ℝ) + 1)) *
            Real.log (rationalProjectiveHeight (fun i => (x i : ℚ)) : ℝ)) →
        ∃ y : Fin n → ℚ, y ≠ 0 ∧ (∑ i, y i * (x i : ℚ)) = 0 ∧
          Real.log (rationalProjectiveHeight y : ℝ) ≤ bound

/-- Rationalize the exponent margin, clear the logarithmic cutoff and
normalize the rational vector delivered by the effective theorem. -/
theorem boundedNormalsOfNormalizedRationalSubspace (thm : NormalizedRationalSubspaceTheorem) :
    LargePrimitiveHyperplaneBound := by
  intro n hn S hs a b ε ep
  obtain ⟨t, ht⟩ := exists_nat_gt ε⁻¹
  have tpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have margin : 1 / ((t : ℝ) + 1) ≤ ε := by
    apply (div_le_iff₀ tpos).mpr
    have e : ε⁻¹ * ε = 1 := inv_mul_cancel₀ ep.ne'
    nlinarith
  obtain ⟨cutoff, bound, normal⟩ := thm n hn S hs a b t
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp cutoff)
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp bound)
  refine ⟨N, B, ?_⟩
  intro x xn primitive big small
  have hx : x ≠ 0 := by
    intro eq
    exact xn ⟨0, by omega⟩ (by rw [eq]; rfl)
  let H : ℝ := minimalTupleHeight x
  have hp : 0 < H := by unfold H; exact_mod_cast minimalTupleHeight_pos hx
  have h1 : 1 ≤ H := by unfold H; exact_mod_cast minimalTupleHeight_pos hx
  have read : rationalProjectiveHeight (fun i => (x i : ℚ)) = minimalTupleHeight x :=
    rationalProjectiveHeight_eq ⟨hx, primitive, 1, one_ne_zero, fun _ => (one_mul _).symm⟩
  have cutoff_lt : cutoff < Real.log H := by
    apply (Real.lt_log_iff_exp_lt hp).mpr
    exact hN.trans (by unfold H; exact_mod_cast big)
  have exponents : H^(-ε) ≤ H^(-(1 / ((t : ℝ) + 1))) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have normalized : normalizedRationalFormsProduct S a b x ≤
      Real.exp (-((n : ℝ) + 1 / ((t : ℝ) + 1)) * Real.log H) := by
    rw [normalizedRationalFormsProduct_eq S hs a b x primitive]
    change rationalFormsProduct S a b x / H^n ≤ _
    rw [div_le_iff₀ (pow_pos hp _)]
    calc
      rationalFormsProduct S a b x ≤ H^(-ε) := small.le
      _ ≤ H^(-(1 / ((t : ℝ) + 1))) := exponents
      _ = Real.exp (-((n : ℝ) + 1 / ((t : ℝ) + 1)) * Real.log H) * H^n := by
        rw [mul_comm (-((n : ℝ) + 1 / ((t : ℝ) + 1))) (Real.log H),
          ← Real.rpow_def_of_pos hp, ← Real.rpow_natCast,
          ← Real.rpow_add hp]
        congr 1
        ring
  obtain ⟨y, yn, zy, height⟩ := normal x hx primitive
    (by simpa only [read] using cutoff_lt) (by simpa only [read] using normalized)
  obtain ⟨z, zrep⟩ := existsPrimitiveRepresentative yn
  have readZ := rationalProjectiveHeight_eq zrep
  obtain ⟨zn, _, c, cn, eq⟩ := zrep
  refine ⟨z, zn, ?_, (primitiveNormalPreservesDot cn eq x).mp zy⟩
  rw [readZ] at height
  have zp : (0 : ℝ) < minimalTupleHeight z := by exact_mod_cast minimalTupleHeight_pos zn
  have zB := (Real.log_le_iff_le_exp zp).mp height |>.trans hB.le
  exact_mod_cast zB

theorem reciprocalOfNormalizedRationalSubspace
    (thm : NormalizedRationalSubspaceTheorem)
    (specialize : ConstantRaySpecialization) (purity : ConstantRayPurity) :
    ArticleI.Reciprocal :=
  WindowRawArrays.reciprocalOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace thm) specialize purity

end ArticleI.Manuscript
