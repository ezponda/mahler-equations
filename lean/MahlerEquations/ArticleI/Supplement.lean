import MahlerEquations.ArticleI
import Statements.EffectiveSubspaceProved
import Matveev.Statement

/-!
# Article I: supplementary proofs of the two published inputs

The rest of the development of Article I has the two results that the article takes from the literature as arguments, `[ExternalInput.Evertse]` and
`[ExternalInput.Logarithms]`. This file, **the only one that imports the libraries of `third_party/subspace` and `third_party/matveev`**, proves both and declares them as
instances. After `import MahlerEquations.ArticleI.Supplement`, every theorem of `Main.lean` and `Results.lean` holds without these arguments.

* `evertseCorollary`, input (a): from an effective subspace theorem over number fields, of which only the case of rational forms and integral points is used.
  The imported statement is much stronger than input (a), and its proof has not been reviewed as mathematics (`TRUST.md`).
* `logarithmBound`, input (b): from the bound of Matveev in the real case with explicit constants.

The theorems at the end are those of `Main.lean` that use an input, without the arguments. They add nothing to the proofs.
-/

set_option autoImplicit false

noncomputable section

namespace MahlerEquations.ArticleI.Supplement

open _root_.ArticleI _root_.ArticleI.Manuscript

/-! ## The two inputs -/

/-- The subspace theorem over `ℚ` for the real and finitely many `p`-adic absolute values, from the imported theorem. -/
theorem rationalSubspace : RationalPadicSubspaceTheorem :=
  rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace
        (show PublishedEffectiveSubspaceTheorem from w546447.w765667))))

/-- **Input (a)**, as printed in Section 3, from the imported subspace theorem. -/
theorem evertseCorollary : EvertseCorollary := by
  intro n _ S hS ε h0 h1
  have fin := primitiveBandFinitenessOfSubspace rationalSubspace S hS (n + 1) (1 - ε) (by linarith) (by linarith)
  refine fin.subset ?_
  rintro z ⟨hz, hk, hs, hU, hm⟩
  have mass : ((∏ i, (|(z i : ℚ)| * ∏ p ∈ S, padicNorm p (z i)) : ℚ) : ℝ) =
      ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) := by
    rw [Finset.prod_congr rfl fun i _ => outsideBandMass_eq S hS (z i) (hz i)]
    push_cast; rfl
  exact ⟨hz, ⟨Finset.univ_nonempty, hs, fun U hU' hn => hU U hn hU'.ne⟩,
    fun k h => hk k fun i => Int.natCast_dvd.mpr (h i), mass ▸ hm⟩

section
open Real

/-- **Input (b)**, as printed in Section 3, from the imported theorem `Matveev.matveev_real` with `D = 1` and `A_i = log p_i`. The proof does not use
that the primes are distinct. -/
theorem logarithmBound {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (_hd : Function.Injective p) :
    ∃ C : ℝ, ∀ (b : Fin k → ℤ) (B : ℝ), 2 ≤ B → (∀ i, |(b i : ℝ)| ≤ B) →
      (∑ i, (b i : ℝ) * log (p i)) ≠ 0 →
      B ^ (-C) ≤ |∑ i, (b i : ℝ) * log (p i)| := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun b B _ _ h => absurd (by simp) h⟩
  have l2 : (1 / 2 : ℝ) < log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have two (i : Fin k) : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  have ppos (i : Fin k) : (0 : ℝ) < p i := by linarith [two i]
  have lpos (i : Fin k) : 0 ≤ log (p i : ℝ) := log_nonneg (by linarith [two i])
  set c₀ : ℝ := Matveev.CReal k * ∏ i, log (p i : ℝ) with hc₀
  have c₀pos : 0 ≤ c₀ := by
    refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => lpos i)
    unfold Matveev.CReal; positivity
  refine ⟨3 * c₀ + 2, fun b B hB hbB hΛ => ?_⟩
  set Λ : ℝ := ∑ i, (b i : ℝ) * log (p i) with hΛdef
  -- The product y = ∏ pᵢ^bᵢ in ℝ is exp Λ.
  set y : ℝ := ∏ i, (p i : ℝ) ^ b i with hy
  have ypos : 0 < y := Finset.prod_pos fun i _ => zpow_pos (ppos i) _
  have logy : log y = Λ := by
    rw [hy, Real.log_prod (fun i _ => (zpow_pos (ppos i) _).ne')]
    exact Finset.sum_congr rfl fun i _ => Real.log_zpow _ _
  have yexp : y = exp Λ := by rw [← logy, exp_log ypos]
  -- Hypotheses of `matveev_real` over ℚ with σ the real embedding.
  let σ : ℚ →+* ℝ := Rat.castHom ℝ
  let x : Fin k → ℚ := fun i => (p i : ℚ)
  have hx (i : Fin k) : 0 < σ (x i) := by simpa [σ, x] using ppos i
  have hA (i : Fin k) : Height.logHeight₁ (x i) ≤ log (p i : ℝ) ∧
      |log (σ (x i))| ≤ log (p i : ℝ) ∧ (0.16 : ℝ) ≤ log (p i : ℝ) := by
    have : NeZero (p i) := ⟨(hp i).ne_zero⟩
    refine ⟨by simp [x, Rat.logHeight₁_natCast], by simp [σ, x, abs_of_nonneg (lpos i)], ?_⟩
    have := Real.log_le_log (by norm_num) (two i)
    rw [show (0.16 : ℝ) = 4 / 25 by norm_num]
    linarith
  have σprod : σ (∏ i, x i ^ b i) = y := by
    simp [σ, x, hy, map_prod, map_zpow₀]
  have hne : (∏ i, x i ^ b i) ≠ 1 := by
    intro h1
    apply hΛ
    rw [← logy, ← σprod, h1, map_one, log_one]
  have h := Matveev.matveev_real σ hk x hx b (fun i => log (p i : ℝ)) hA B hbB hne
  simp only [Module.finrank_self, Nat.cast_one, one_pow, mul_one, log_one, add_zero] at h
  rw [σprod, yexp] at h
  -- h : -(CReal k * (1 + log B) * ∏ log pᵢ) < log |exp Λ - 1|
  have key : exp (-(c₀ * (1 + log B))) < |exp Λ - 1| := by
    have hpos : 0 < |exp Λ - 1| := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun he => hΛ ?_)
      rw [← logy, yexp, he, log_one]
    rw [← exp_log hpos]
    refine exp_lt_exp.mpr (lt_of_eq_of_lt ?_ h)
    rw [hc₀]; ring
  have logB : log 2 ≤ log B := log_le_log (by norm_num) hB
  have rp : B ^ (-(3 * c₀ + 2)) = exp (log B * (-(3 * c₀ + 2))) :=
    Real.rpow_def_of_pos (by linarith) _
  rcases le_or_gt |Λ| 1 with small | large
  · have e2 := Real.abs_exp_sub_one_le small
    have gap : 1 ≤ -(c₀ * (1 + log B)) - log B * (-(3 * c₀ + 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ log B by linarith) c₀pos]
    have step : exp (log B * (-(3 * c₀ + 2))) * 2 ≤ exp (-(c₀ * (1 + log B))) := by
      have e1 := add_one_le_exp (-(c₀ * (1 + log B)) - log B * (-(3 * c₀ + 2)))
      calc exp (log B * (-(3 * c₀ + 2))) * 2
          ≤ exp (log B * (-(3 * c₀ + 2))) *
              exp (-(c₀ * (1 + log B)) - log B * (-(3 * c₀ + 2))) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = exp (-(c₀ * (1 + log B))) := by rw [← exp_add]; ring_nf
    rw [rp]
    linarith
  · have : B ^ (-(3 * c₀ + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    linarith

end

instance evertse : ExternalInput.Evertse := ⟨evertseCorollary⟩

instance logarithms : ExternalInput.Logarithms := ⟨logarithmBound⟩

/-! ## The principal theorems that use an input, without hypotheses -/

section
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Theorem A** (`toc:rank`). -/
theorem rank_preservation : type_of% (@ArticleI.rank_preservation evertse logarithms) := ArticleI.rank_preservation

/-- **Theorem 2.1 (b)** (`main`). -/
theorem symbols_values_of_pisot_salem : type_of% (@ArticleI.symbols_values_of_pisot_salem S L I _ evertse) := ArticleI.symbols_values_of_pisot_salem

/-- **Theorem 2.1 (c)** (`main`). -/
theorem symbols_values_at_common_place : type_of% (@ArticleI.symbols_values_at_common_place evertse) := ArticleI.symbols_values_at_common_place

/-- **Theorem 6.3** (`paircones`). -/
theorem symbols_values_of_strict_cover : type_of% (@ArticleI.symbols_values_of_strict_cover S L I _ evertse) := ArticleI.symbols_values_of_strict_cover

/-- **Theorem 8.1** (`localbound`), under the support condition of Theorem 6.3. -/
theorem lower_bound_of_strict_cover : type_of% (@ArticleI.lower_bound_of_strict_cover S L I _ evertse) := ArticleI.lower_bound_of_strict_cover

/-- **Theorem 9.2** (`thin`), the three assertions. Only (b) uses input (a). -/
theorem finite_trace_theorem : type_of% (@ArticleI.finite_trace_theorem evertse) := ArticleI.finite_trace_theorem

/-- **Theorem 9.2 (b)** (`thin`). -/
theorem finite_trace_linear_bound : type_of% (@ArticleI.finite_trace_linear_bound_of_evertse evertseCorollary S L I _) :=
  ArticleI.finite_trace_linear_bound_of_evertse evertseCorollary

/-- **Theorem 14.1** (`sp:t`), the values. -/
theorem polynomial_seed_values : type_of% (@ArticleI.polynomial_seed_values S I _ logarithms) := ArticleI.polynomial_seed_values

/-- **Theorem 14.1** (`sp:t`), the lower bound. -/
theorem polynomial_seed_lower_bound : type_of% (@ArticleI.polynomial_seed_lower_bound S I _ logarithms) := ArticleI.polynomial_seed_lower_bound

/-- The series displayed after **Theorem 14.1** (`sp:t`). -/
theorem three_prime_series_transcendental : type_of% (@ArticleI.three_prime_series_transcendental logarithms) := ArticleI.three_prime_series_transcendental

/-- **Corollary 14.4** (`sp:finite`), the values. -/
theorem polynomial_seed_values_at_place : type_of% (@ArticleI.polynomial_seed_values_at_place S I _ logarithms) := ArticleI.polynomial_seed_values_at_place

/-- **Corollary 14.4** (`sp:finite`), the lower bound. -/
theorem polynomial_seed_lower_bound_at_place : type_of% (@ArticleI.polynomial_seed_lower_bound_at_place S I _ logarithms) := ArticleI.polynomial_seed_lower_bound_at_place

/-- **Corollary 17.3** (`singleorbit`), first assertion. -/
theorem common_place_of_contracting_place : type_of% (@ArticleI.common_place_of_contracting_place evertse) := ArticleI.common_place_of_contracting_place

end

/-- **Theorem A (2)** (`toc:rank`). -/
theorem rank_preservation_case_two : type_of% (@ArticleI.rank_preservation_case_two evertse) := ArticleI.rank_preservation_case_two

/-- **Theorem A (3)** (`toc:rank`). -/
theorem rank_preservation_case_three : type_of% (@ArticleI.rank_preservation_case_three logarithms) := ArticleI.rank_preservation_case_three

/-- **Corollary 1.3** (`infiniteprimes`). -/
theorem infinite_prime_sets : type_of% (@ArticleI.infinite_prime_sets evertse logarithms) := ArticleI.infinite_prime_sets

/-- **Theorem 9.2** (`thin`). -/
theorem finite_trace_three_assertions : type_of% (@ArticleI.finite_trace_three_assertions evertse) := ArticleI.finite_trace_three_assertions

/-- **Theorem 10.1** (`descent`). -/
theorem band_independence_at_place : type_of% (@ArticleI.band_independence_at_place evertse) := ArticleI.band_independence_at_place

end MahlerEquations.ArticleI.Supplement

/-- An earlier name of `MahlerEquations.ArticleI.Supplement.finite_trace_linear_bound`. -/
alias MahlerEquations.ArticleI.finite_trace_linear_bound_unconditional := MahlerEquations.ArticleI.Supplement.finite_trace_linear_bound
