import CandidateI.Thin.ConsLifts
import ArticleOne.I4ContactoStrictDependent

/-!
# Article I, Section 8: "Approximation at fixed degree"

* `supNorm R`: `‖R‖_∞`, the largest absolute value of a coefficient.
* `approximation_of_strictLocal`: from the bound of Theorem 8.1 under a strict cover (`StrictLocalBound`) for a single
  transcendental value `y`, `|R(y)| ≥ (2 + ‖R‖_∞)^{-κ}` for every nonzero `R ∈ ℤ[Y]` of degree at most `u`.
* `face_bound_not_power`: the bound of Theorem 8.1 under Theorem 2.8, `exp{-C₁ h exp(C₂ (log log h)^a)}`, is smaller
  than every fixed power `exp(-κ h)` for large `h`.
The statement with input (a) as the only hypothesis is in `CandidateI.Sections.InfiniteTraceInputs`.
No external input is used in this module.
-/

set_option autoImplicit false
open ArticleI Filter

namespace CandidateI.Sections
noncomputable section

/-- `‖R‖_∞`. -/
def supNorm (R : Polynomial ℤ) : ℕ := R.support.sup fun n => (R.coeff n).natAbs

theorem coeff_le_supNorm (R : Polynomial ℤ) (n : ℕ) : (R.coeff n).natAbs ≤ supNorm R := by
  by_cases h : n ∈ R.support
  · exact Finset.le_sup (f := fun n => (R.coeff n).natAbs) h
  · rw [Polynomial.notMem_support_iff.1 h]
    exact Nat.zero_le _

/-- The polynomials of bounded degree and height are finitely many. -/
theorem finite_box (u M : ℕ) : {R : Polynomial ℤ | R.natDegree ≤ u ∧ supNorm R ≤ M}.Finite := by
  let g : Polynomial ℤ → (Fin (u + 1) → ℤ) := fun R i => R.coeff i
  refine Set.Finite.of_finite_image (f := g) ((Set.finite_Icc (fun _ => -(M : ℤ)) fun _ => (M : ℤ)).subset ?_) ?_
  · rintro _ ⟨R, ⟨-, hM⟩, rfl⟩
    have h : ∀ i : Fin (u + 1), |R.coeff i| ≤ (M : ℤ) := fun i => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (coeff_le_supNorm R i).trans hM
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  · rintro R ⟨hR, -⟩ Q ⟨hQ, -⟩ e
    ext n
    by_cases hn : n < u + 1
    · exact congrFun e ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `R` as a polynomial in the variable of a list with one element. -/
def one (R : Polynomial ℤ) : MvPolynomial Unit ℤ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm R

theorem one_coeff (R : Polynomial ℤ) (d : Unit →₀ ℕ) : (one R).coeff d = R.coeff (d ()) :=
  MvPolynomial.coeff_uniqueAlgEquiv_symm ℤ R d

theorem one_degree (R : Polynomial ℤ) : (one R).totalDegree ≤ R.natDegree := by
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.mem_support_iff, one_coeff] at hd
  have e : (d.sum fun _ e => e) = d () := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp
  rw [e]
  exact Polynomial.le_natDegree_of_ne_zero hd

theorem one_height (R : Polynomial ℤ) :
    I4Contacto.height51 (one R) = Real.log (2 + (supNorm R : ℝ)) := by
  unfold I4Contacto.height51
  congr 3
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.sup_le fun n hn => ?_)
  · rw [one_coeff]
    exact coeff_le_supNorm R _
  · have e : (one R).coeff (Finsupp.single () n) = R.coeff n := by
      rw [one_coeff, Finsupp.single_eq_same]
    rw [← e]
    refine Finset.le_sup (f := fun j => ((one R).coeff j).natAbs) ?_
    rw [MvPolynomial.mem_support_iff, e]
    exact Polynomial.mem_support_iff.1 hn

theorem one_eval {F : Type} [CommRing F] (y : Unit → F) (R : Polynomial ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom F) y (one R) = Polynomial.aeval (y ()) R := by
  have h : (MvPolynomial.eval₂Hom (Int.castRingHom F) y).comp
      ((MvPolynomial.uniqueAlgEquiv ℤ Unit).symm : Polynomial ℤ ≃+* MvPolynomial Unit ℤ).toRingHom =
      (Polynomial.aeval (y ()) : Polynomial ℤ →ₐ[ℤ] F).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  exact congrArg (fun g : Polynomial ℤ →+* F => g R) h

/-- **Section 8, "Approximation at fixed degree"**, from the linear bound of Theorem 8.1. `y` is the value of the
single series `f` of the list. -/
theorem approximation_of_strictLocal {f : Unit → Series} {α : K}
    (bound : I4Contacto.Effective.StrictLocalBound CandidateI.Thin.Cons.embedQ f α) {y : ℂ}
    (hy : (I4Contacto.values51 CandidateI.Thin.Cons.embedQ α f () : ℂ) = y)
    (tr : Transcendental ℚ y) (u : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ u →
      (2 + (supNorm R : ℝ)) ^ (-κ) ≤ ‖Polynomial.aeval y R‖ := by
  subst hy
  have ne (R : Polynomial ℤ) (hR : R ≠ 0) : Polynomial.aeval
      (I4Contacto.values51 CandidateI.Thin.Cons.embedQ α f () : ℂ) R ≠ 0 := by
    intro z
    refine tr ⟨R.map (algebraMap ℤ ℚ), fun h => hR ?_, ?_⟩
    · exact Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h.trans (Polynomial.map_zero _).symm)
    · rw [Polynomial.aeval_map_algebraMap]
      exact z
  obtain ⟨⟨-, ker⟩, est⟩ := bound
  obtain ⟨C, h₀, hC, est⟩ := est u
  obtain ⟨M, hM⟩ : ∃ M : ℕ, Real.exp h₀ ≤ M := exists_nat_ge _
  obtain ⟨c, hc, hc1, low⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ u →
      supNorm R ≤ M → c ≤ ‖Polynomial.aeval
        (I4Contacto.values51 CandidateI.Thin.Cons.embedQ α f () : ℂ) R‖ := by
    have fin' : {R : Polynomial ℤ | R ≠ 0 ∧ R.natDegree ≤ u ∧ supNorm R ≤ M}.Finite :=
      (finite_box u M).subset fun R h => h.2
    by_cases e : {R : Polynomial ℤ | R ≠ 0 ∧ R.natDegree ≤ u ∧ supNorm R ≤ M}.Nonempty
    · obtain ⟨R₀, h0, hmin⟩ := Set.exists_min_image _ (fun R => ‖Polynomial.aeval
        (I4Contacto.values51 CandidateI.Thin.Cons.embedQ α f () : ℂ) R‖) fin' e
      exact ⟨min _ 1, lt_min (norm_pos_iff.2 (ne R₀ h0.1)) one_pos, min_le_right _ _,
        fun R a b c => (min_le_left _ _).trans (hmin R ⟨a, b, c⟩)⟩
    · exact ⟨1, one_pos, le_rfl, fun R a b c => absurd ⟨R, a, b, c⟩ e⟩
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max C (Real.log c⁻¹ / Real.log 2), lt_max_of_lt_left hC, fun R hR du => ?_⟩
  have b2 : (2 : ℝ) ≤ 2 + (supNorm R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (supNorm R)]
  have b0 : (0 : ℝ) < 2 + (supNorm R : ℝ) := by linarith
  by_cases small : supNorm R ≤ M
  · refine le_trans ?_ (low R hR du small)
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_right _ _))).trans ?_
    rw [Real.rpow_def_of_pos b0, ← Real.le_log_iff_exp_le hc]
    have h : 0 ≤ Real.log c⁻¹ := by
      rw [Real.log_inv]
      linarith [Real.log_nonpos hc.le hc1]
    have k : Real.log 2 ≤ Real.log (2 + (supNorm R : ℝ)) := Real.log_le_log two_pos b2
    have t : Real.log c⁻¹ ≤ Real.log (2 + (supNorm R : ℝ)) * (Real.log c⁻¹ / Real.log 2) := by
      calc Real.log c⁻¹ = Real.log 2 * (Real.log c⁻¹ / Real.log 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right k (div_nonneg h l2.le)
    have i : Real.log c⁻¹ = -Real.log c := Real.log_inv c
    linarith
  · have hb : h₀ ≤ I4Contacto.height51 (one R) := by
      rw [one_height, Real.le_log_iff_exp_le b0]
      have : (M : ℝ) ≤ supNorm R := by exact_mod_cast (not_le.1 small).le
      linarith
    have out : MvPolynomial.map (Int.castRingHom K) (one R) ∉ Ideal.span (generators f α) := by
      rw [← ker, RingHom.mem_ker]
      intro z
      refine ne R hR ?_
      have e : MvPolynomial.eval₂Hom CandidateI.Thin.Cons.embedQ
          (I4Contacto.values51 CandidateI.Thin.Cons.embedQ α f)
          (MvPolynomial.map (Int.castRingHom K) (one R)) = 0 := z
      rw [MvPolynomial.eval₂Hom_map_hom,
        RingHom.ext_int (CandidateI.Thin.Cons.embedQ.comp (Int.castRingHom K)) (Int.castRingHom _),
        one_eval] at e
      exact e
    have h := est (one R) out ((one_degree R).trans du) hb
    rw [one_eval, one_height] at h
    refine le_trans ?_ h
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left _ _))).trans ?_
    rw [Real.rpow_def_of_pos b0]
    exact le_of_eq (congrArg Real.exp (by ring))

/-- "The general estimate with exponent `h^{1+o(1)}` alone gives no such fixed power": for `C₁, C₂, a > 0` and every
`κ`, `exp{-C₁ h exp(C₂ (log log h)^a)} < exp(-κ h)` for all large `h`. -/
theorem face_bound_not_power {C₁ C₂ a : ℝ} (h1 : 0 < C₁) (h2 : 0 < C₂) (ha : 0 < a) (κ : ℝ) :
    ∀ᶠ h : ℝ in atTop, Real.exp (-(C₁ * h * Real.exp (C₂ * Real.log (Real.log h) ^ a))) <
      Real.exp (-(κ * h)) := by
  have t : Tendsto (fun h : ℝ => Real.exp (C₂ * Real.log (Real.log h) ^ a)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((tendsto_rpow_atTop ha).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).const_mul_atTop h2)
  filter_upwards [t.eventually_gt_atTop (κ / C₁), eventually_gt_atTop 0] with h big pos
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  have := (div_lt_iff₀ h1).1 big
  nlinarith

end
end CandidateI.Sections
