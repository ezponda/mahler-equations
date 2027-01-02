import CandidateI.Principal
import CandidateI.Places
import CandidateI.SparsePlaceRank
import CandidateI.Thin.FromInput
import CandidateI.AnyBasis.Descent
import CandidateI.InfinitePrimes
import CandidateI.Sections.IndependenceOverClosure
import CandidateI.Orbits.LocalFields

/-!
# Statements of Article I in the form in which the article uses them

* `theorem_A_1`, `theorem_A_2`, `theorem_A_3`: Theorem A, one theorem for each case, with the published input of that case only.
* `theorem_9_2`: Theorem 9.2, (a), (b) and (c), with every condition written out.
* `theorem_10_1`: the first assertion of Theorem 10.1, over the field of all algebraic numbers.

Three facts that compare a convention of the formal statements with the one of the article:

* `class_rank_eq_laurent`: a list has the same rank in `K[[z]]` modulo rational functions as in `K((z))/K(z)`.
* `exists_realization_of_embed`: the embeddings of Theorem 2.1 (c) exist with the given one at the initial place.
* `finite_place_normalization`: the norm at a finite place is a power, with exponent at least 1, of the absolute value of the article.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField Filter
open IsDedekindDomain
open CandidateI.PrincipalNotation
open CandidateI.Thin.Final (listSupport limitingSupport trace haff idealForms)
open scoped Classical IntermediateField ComplexConjugate

namespace CandidateI.Direct
noncomputable section

/-! ## Classes -/

/-- The classes of Section 1. A power series is a quotient of polynomials with denominator nonzero at `0` if and only if it is the
expansion at `0` of an element of `K(z)`. Hence `K[[z]]` modulo the first is a subspace of `K((z))/K(z)`. -/
theorem mem_rational_iff (f : Series) :
    f ∈ rational ↔ ∃ r : RatFunc K, (r : LaurentSeries K) = (f : LaurentSeries K) := by
  constructor
  · rintro ⟨N, D, hD, eq⟩
    have D0 : D ≠ 0 := by rintro rfl; simp at hD
    have nz : ((D : RatFunc K) : LaurentSeries K) ≠ 0 := by
      intro z
      apply D0
      have z' : ((D : PowerSeries K) : LaurentSeries K) = 0 := (RatFunc.coe_coe D).trans z
      exact Polynomial.coe_injective K
        ((HahnSeries.ofPowerSeries_injective (Γ := ℤ) (z'.trans (map_zero _).symm)).trans Polynomial.coe_zero.symm)
    refine ⟨(N : RatFunc K) / (D : RatFunc K), ?_⟩
    have e : ((D : PowerSeries K) : LaurentSeries K) * (f : LaurentSeries K) = ((N : PowerSeries K) : LaurentSeries K) := by
      rw [← PowerSeries.coe_mul, eq]
    rw [RatFunc.coe_coe, RatFunc.coe_coe] at e
    rw [map_div₀, div_eq_iff nz, mul_comm]
    exact e.symm
  · rintro ⟨r, hr⟩
    have den : ((r.denom : RatFunc K) : LaurentSeries K) * (r : LaurentSeries K) = ((r.num : RatFunc K) : LaurentSeries K) := by
      rw [← map_mul]
      congr 1
      have h := RatFunc.num_div_denom r
      have nz : algebraMap (Polynomial K) (RatFunc K) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
      rw [mul_comm]
      exact ((div_eq_iff nz).mp h).symm
    rw [hr, ← RatFunc.coe_coe, ← RatFunc.coe_coe, ← PowerSeries.coe_mul] at den
    have eq : (r.denom : Series) * f = (r.num : Series) := HahnSeries.ofPowerSeries_injective (Γ := ℤ) den
    refine ⟨r.num, r.denom, fun z => ?_, eq⟩
    have dX : (Polynomial.X : Polynomial K) ∣ r.denom := Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
    have nX : (Polynomial.X : Polynomial K) ∣ r.num := by
      rw [Polynomial.X_dvd_iff]
      have c := congrArg PowerSeries.constantCoeff eq
      rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe, Polynomial.X_dvd_iff.mp dX, zero_mul] at c
      exact c.symm
    exact Polynomial.not_isUnit_X (r.isCoprime_num_denom.isUnit_of_dvd' nX dX)

/-- The subspace `K(z)` of `K((z))`. -/
def laurentRational : Submodule K (LaurentSeries K) where
  carrier := {g | ∃ r : RatFunc K, (r : LaurentSeries K) = g}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨r, rfl⟩
    refine ⟨((Polynomial.C c : Polynomial K) : RatFunc K) * r, ?_⟩
    rw [map_mul, ← RatFunc.coe_coe, Polynomial.coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]

/-- **Section 1, "Functional rank".** The rank of a list is the same for the classes in `K[[z]]` modulo rational functions, which the statements of this
project use, and for the classes in `K((z))/K(z)`, which the article uses. -/
theorem class_rank_eq_laurent {I : Type} (f : I → Series) :
    Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) =
      Module.finrank K (Submodule.span K (Set.range fun i => laurentRational.mkQ (f i : LaurentSeries K))) := by
  let e : Series →ₗ[K] LaurentSeries K :=
    { toFun := fun g => (g : LaurentSeries K)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun c g => by
        rw [PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, RingHom.id_apply] }
  have comap : rational = laurentRational.comap e := Submodule.ext mem_rational_iff
  let m : Classes →ₗ[K] LaurentSeries K ⧸ laurentRational := rational.mapQ laurentRational e comap.le
  have inj : Function.Injective m := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]; exact comap.ge))
  have image : Submodule.span K (Set.range fun i => laurentRational.mkQ (f i : LaurentSeries K)) =
      (Submodule.span K (Set.range fun i => cl (f i))).map m := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [image]
  exact (Submodule.equivMapOfInjective m inj _).finrank_eq

/-! ## The embeddings of Theorem 2.1 (c) -/

/-- The choice made in Theorem 2.1 (c): an isometric realization of the completions of `ℚ(α)` and an embedding of `K` at each place that extends it,
with the given complex embedding at the initial place. So `symbols_values_at_common_place` applies to it. -/
theorem exists_realization_of_embed (α : K) :
    ∃ (r : PlaceRealization ℚ⟮α⟯) (σ : (v : Place ℚ⟮α⟯) → K →+* evaluationField v),
      (∀ v (x : ℚ⟮α⟯), σ v (x : K) = r.inclusion v (completionEmbedding v x)) ∧
      σ (.inl (InfinitePlace.mk (embed.comp (algebraMap ℚ⟮α⟯ K)))) = embed := by
  set ι : ℚ⟮α⟯ →+* ℂ := embed.comp (algebraMap ℚ⟮α⟯ K) with hι
  let turn (w : InfinitePlace ℚ⟮α⟯) : ℂ →+* ℂ := if w.embedding = ι then RingHom.id ℂ else starRingEnd ℂ
  have norm_turn (w : InfinitePlace ℚ⟮α⟯) (x : ℂ) : ‖turn w x‖ = ‖x‖ := by
    simp only [turn]
    split
    · rfl
    · exact RCLike.norm_conj x
  let r : PlaceRealization ℚ⟮α⟯ :=
    { inclusion := fun v => match v with
        | .inl w => turn w
        | .inr w => evaluationInclusion (.inr w)
      norm_eq := fun v x => by
        cases v with
        | inl w => exact norm_turn w x
        | inr w => exact norm_evaluationInclusion (.inr w) x }
  have initial : (turn (InfinitePlace.mk ι)).comp (InfinitePlace.mk ι).embedding = ι := by
    simp only [turn]
    split
    next h => rw [h]; rfl
    next h =>
      rcases InfinitePlace.embedding_mk_eq ι with e | e
      · exact absurd e h
      · rw [e]
        ext x
        exact Complex.conj_conj (ι x)
  have extend (v : Place ℚ⟮α⟯) : ∃ σ : K →+* evaluationField v,
      σ.comp (algebraMap ℚ⟮α⟯ K) = (r.inclusion v).comp (completionEmbedding v) := by
    cases v with
    | inl w => exact extendCoefficientEmbedding (algebraMap ℚ⟮α⟯ K) ((turn w).comp w.embedding)
    | inr w => exact finiteCoefficientEmbedding w (algebraMap ℚ⟮α⟯ K)
  choose σ hσ using extend
  let σ' : (v : Place ℚ⟮α⟯) → K →+* evaluationField v :=
    Function.update σ (.inl (InfinitePlace.mk ι)) embed
  refine ⟨r, σ', fun v x => ?_, Function.update_self _ _ _⟩
  by_cases h : v = .inl (InfinitePlace.mk ι)
  · subst h
    have e : σ' (.inl (InfinitePlace.mk ι)) = embed := Function.update_self _ _ _
    rw [e]
    exact (RingHom.congr_fun initial x).symm
  · have e : σ' v = σ v := Function.update_of_ne h _ _
    rw [e]
    exact RingHom.congr_fun (hσ v) x

/-! ## Absolute values at the finite places -/

/-- **Normalization at a finite place.** The norm of `evaluationField v` is the absolute value of the article to a power `d ≥ 1`: `‖·‖^(1/d)` restricts to
the `p`-adic absolute value of `ℚ`, `|p| = 1/p`. So a lower bound `exp (-A)`, `A ≥ 0`, and an upper bound for `log⁺ ‖x‖⁻¹`, hold for the absolute value of
the article with the same constants. -/
theorem finite_place_normalization {E : Type} [Field E] [NumberField E] (v : FinitePlace E) :
    ∃ (p : ℕ) (d : ℝ), p.Prime ∧ 1 ≤ d ∧
      (∀ q : ℚ, ‖(q : evaluationField (.inr v : Place E))‖ ^ d⁻¹ = (padicNorm p q : ℝ)) ∧
      ∀ x : evaluationField (.inr v : Place E),
        (∀ A : ℝ, 0 ≤ A → Real.exp (-A) ≤ ‖x‖ → Real.exp (-A) ≤ ‖x‖ ^ d⁻¹) ∧
        Real.posLog (‖x‖ ^ d⁻¹)⁻¹ ≤ Real.posLog ‖x‖⁻¹ := by
  obtain ⟨p, prime, equiv⟩ := CandidateI.Orbits.LocalFields.exists_padic v
  obtain ⟨d, dp, h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp equiv.symm
  have read (q : ℚ) : v (algebraMap ℚ E q) = (padicNorm p q : ℝ) ^ d := (congrFun h q).symm
  have readNat (n : ℕ) : v (n : E) = (padicNorm p n : ℝ) ^ d := by
    have r := read n
    rwa [map_natCast] at r
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr prime.out.pos
  have nonneg (q : ℚ) : (0 : ℝ) ≤ (padicNorm p q : ℝ) := Rat.cast_nonneg.mpr (padicNorm.nonneg q)
  have atp : v (p : E) = ((p : ℝ)⁻¹) ^ d := by
    rw [readNat, padicNorm.padicNorm_p prime.out.one_lt, Rat.cast_inv, Rat.cast_natCast]
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast prime.out.one_lt)
  -- the norm of the prime ideal is a multiple of `p`
  set N := Ideal.absNorm v.maximalIdeal.asIdeal with hN
  have small : v (N : E) < 1 := by
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 E) E), FinitePlace.norm_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  have dvd : p ∣ N := by
    rw [readNat, Real.rpow_lt_one_iff' (nonneg _) dp] at small
    exact (padicNorm.nat_lt_one_iff N).mp (by exact_mod_cast small)
  have N1 : 1 < N := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have le : (p : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd (by omega) dvd
  have pn : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr prime.out.ne_zero
  have key := FinitePlace.apply_mul_absNorm_pow_eq_one v pn
  have cp : ((p : 𝓞 E) : E) = (p : E) := map_natCast (algebraMap (𝓞 E) E) p
  rw [cp, ← hN] at key
  set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {(p : 𝓞 E)})
  have vp : v (p : E) < 1 := atp ▸ Real.rpow_lt_one (inv_nonneg.mpr pp.le) p1 dp
  have m0 : m ≠ 0 := by
    intro z
    rw [z, pow_zero, mul_one] at key
    exact vp.ne key
  have big : (p : ℝ) ≤ (N : ℝ) ^ m := le.trans (le_self_pow₀ (by exact_mod_cast N1.le) m0)
  have bound : v (p : E) ≤ (p : ℝ)⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left key]
    exact inv_anti₀ pp big
  have d1 : 1 ≤ d := by
    by_contra lt
    have s := Real.rpow_lt_rpow_of_exponent_gt (inv_pos.mpr pp) p1 (not_le.mp lt)
    rw [Real.rpow_one, ← atp] at s
    exact (s.trans_le bound).false
  have cast (q : ℚ) : ‖(q : evaluationField (.inr v : Place E))‖ = v (algebraMap ℚ E q) := by
    let f : E →+* evaluationField (.inr v : Place E) := (evaluationInclusion (.inr v)).comp (completionEmbedding (.inr v))
    have e : (q : evaluationField (.inr v : Place E)) = f (algebraMap ℚ E q) := by
      rw [eq_ratCast (algebraMap ℚ E) q, map_ratCast]
    rw [e]
    exact (norm_evaluationInclusion (.inr v : Place E) _).trans (norm_completionEmbedding (.inr v : Place E) _)
  have i1 : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ d1
  refine ⟨p, d, prime.out, d1, fun q => ?_, fun x => ⟨fun A A0 low => ?_, ?_⟩⟩
  · rw [cast, read]
    exact Real.rpow_rpow_inv (nonneg _) dp.ne'
  · have pos : 0 < ‖x‖ := (Real.exp_pos _).trans_le low
    rcases le_total ‖x‖ 1 with h1 | h1
    · refine low.trans ?_
      have s := Real.rpow_le_rpow_of_exponent_ge pos h1 i1
      rwa [Real.rpow_one] at s
    · exact (Real.exp_le_one_iff.mpr (by linarith)).trans (Real.one_le_rpow h1 (inv_nonneg.mpr dp.le))
  · rw [← Real.inv_rpow (norm_nonneg x)]
    have u0 : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
    rcases le_total ‖x‖⁻¹ 1 with h1 | h1
    · have z : Real.posLog (‖x‖⁻¹ ^ d⁻¹) = 0 := by
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (Real.rpow_nonneg u0 _)]
        exact Real.rpow_le_one u0 h1 (inv_nonneg.mpr dp.le)
      rw [z]
      exact Real.posLog_nonneg
    · refine Real.posLog_le_posLog (neg_one_lt_zero.le.trans (Real.rpow_nonneg u0 _)) ?_
      have s := Real.rpow_le_rpow_of_exponent_le h1 i1
      rwa [Real.rpow_one] at s

/-! ## Theorem A, one theorem for each case -/

/-- **Theorem A (1)** (Rank preservation at algebraic points; label `toc:rank`): the exponent differences of all the operators together span
at most two dimensions. The conclusion holds at every contracting place of every nonzero algebraic point. The given complex embedding, for
`0 < |α| < 1`, is the case `β = α`, `φ = embed`.
Uses: none.
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(β)`. -/
theorem theorem_A_1 {I : Type} [Fintype I] (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i)
    (two_directions : Module.finrank ℚ ↥(⨆ i, CandidateI.Width.diffSpan
      (widen (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (P i))) ≤ 2)
    (β : K) (nz : β ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ β‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ β) (f i) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
      R1.functionalDegree f =
        (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {Q | ∃ (c : I → K) (k : K),
          RegularValue (∑ i, c i • f i) β k ∧ Q = (∑ i, C (c i) * X i) - C k} := by
  have hr (i : I) : AllowedRHS (applyOp (S i) (P i) (f i)) := (equation i).symm ▸ hR i
  obtain ⟨vals, bound, fun_rank⟩ :=
    CandidateI.Places.atPlaceVaryingValues S hS P hP hf hr two_directions v φ nz lt
  exact ⟨_, vals, bound.1.1.trans fun_rank.symm, fun_rank, bound.1.2⟩

/-- **Theorem A (2)** (Rank preservation at algebraic points; label `toc:rank`): the condition (PS) at `α`, in the given complex embedding.
Uses: input (a).
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`. -/
theorem theorem_A_2 [ExternalInput.Evertse] {I : Type} [Fintype I] (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) (e : ℕ) (he : 1 ≤ e) (integral : IsIntegral ℤ ((embed α)⁻¹ ^ e))
    (conjugates : ∀ z : ℂ, IsConjRoot ℚ ((embed α)⁻¹ ^ e) z →
      z ≠ (embed α)⁻¹ ^ e → z ≠ conj ((embed α)⁻¹ ^ e) → ‖z‖ ≤ 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (f i) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
      R1.functionalDegree f =
        (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
        Ideal.span {Q | ∃ (c : I → K) (k : K),
          RegularValue (∑ i, c i • f i) α k ∧ Q = (∑ i, C (c i) * X i) - C k} := by
  have hr (i : I) : AllowedRHS (applyOp (S i) (P i) (f i)) := (equation i).symm ▸ hR i
  obtain ⟨⟨conv, y, vals, rank, ideal⟩, fun_rank⟩ :=
    I6bA2.atPowerCondition f ⟨nz, lt⟩ ⟨he, integral, conjugates⟩ fun i => ⟨S i, hS i, hf i, P i, hP i, hr i⟩
  exact ⟨y, fun i => CandidateI.PrincipalNotation.absoluteOf (conv i) lt (vals i), rank.trans fun_rank.symm, fun_rank, ideal⟩

/-- **Theorem A (3)** (Rank preservation at algebraic points; label `toc:rank`): polynomial right-hand sides. The conclusion holds at every
contracting place of every nonzero algebraic point. The given complex embedding is the case `β = α`, `φ = embed`.
Uses: input (b).
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(β)`. -/
theorem theorem_A_3 [ExternalInput.Logarithms] {I : Type} [Fintype I] (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (R : I → Polynomial K)
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i)
    (β : K) (nz : β ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ β‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ β) (f i) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
      R1.functionalDegree f =
        (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {Q | ∃ (c : I → K) (k : K),
          RegularValue (∑ i, c i • f i) β k ∧ Q = (∑ i, C (c i) * X i) - C k} := by
  obtain ⟨vals, rank, fun_rank⟩ := CandidateI.SparsePlace.thirdAtPlaceVarying
    (fun i => ⟨S i, hS i, hf i, P i, hP i, R i, equation i⟩) v φ nz lt
  exact ⟨_, vals, rank.1.trans fun_rank.symm, fun_rank, rank.2⟩

/-! ## Theorem 9.2 with its three assertions -/

/-- **Theorem 9.2** (Finite trace of the limiting support; label `thin`), for a list of symbols: the values exist, and (a), (b), (c) hold.
Uses: input (a), for (b) only: `finite_trace_values_and_bound` has (a) and (c) without it.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: clauses (b) and (c) say `R(y) ≠ 0` explicitly, because in Lean `0⁻¹ = 0`. -/
theorem theorem_9_2 [ExternalInput.Evertse] {S : Alphabet} {L : Labels} {I : Type} [Fintype I]
    (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (p : ℕ) (hp : p.Prime) (finite_trace : (trace B p).Finite)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (I4Base.Operators.action hS (B i)) (y i)) ∧
      -- (a)
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
          (Operators.classRank B : Cardinal) ∧
        RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
          Ideal.span (idealForms B α)) ∧
      -- (b)
      (∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R)) ∧
      -- (c)
      (∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R) ^ (1 + ε)) :=
  have vals := CandidateI.Thin.Final.values_exist hS B reg φ lt
  ⟨_, vals, CandidateI.Thin.theorem_9_2 S hS L I B reg p hp finite_trace E v φ α nz lt _ vals⟩

/-! ## Theorem 10.1, independence -/

/-- **Theorem 10.1** (Degree descent under the band condition; label `descent`), first assertion: at some contracting place of `ℚ(α)` the
series converge absolutely and their values are algebraically independent over the field of all algebraic numbers. `α` is the point of the
article, `0 < |α| < 1` in the given complex embedding. `A` is the list of Section 10: for each `i` a type (`ι`, or a conductor, a vector of its
integral basis and an order) and rational weights `c_i(s)`, and `A.series i` is `F_i`. `growth`: for `s ≤ X` the weights and a common denominator
are at most `(X + 2)^p`. `band`: for every sufficiently large `T` and each type, the rows `(c_i(s))_i` with `T ≤ log s ≤ T^B` span the whole
space. The measure of Theorem 10.1 is `band_measure` in `Results.lean`.
Uses: input (a).
Difference: `r` and `σ`, the embeddings at the places, are arbitrary, as in `symbols_values_at_common_place`.
Difference: `bases` is any choice of integral bases for the conductors, and the list is not empty. -/
theorem theorem_10_1 [ExternalInput.Evertse] {bases : CandidateI.AnyBasis.Bases} {S : Alphabet} {I : Type} [Fintype I]
    [Nonempty I] (hS : PrimeSet S) (A : CandidateI.AnyBasis.Data bases S I) {p : ℕ} (growth : A.Bounded p)
    {B : ℝ} (hB : 1 < B) (band : ∀ᶠ T : ℝ in Filter.atTop, A.Spans T (T ^ B))
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
    (r : PlaceRealization ℚ⟮α⟯) (σ : (v : Place ℚ⟮α⟯) → K →+* evaluationField v)
    (extends_r : ∀ v (x : ℚ⟮α⟯), σ v (x : K) = r.inclusion v (completionEmbedding v x)) :
    ∃ v : Place ℚ⟮α⟯, ‖σ v α‖ < 1 ∧
      let _ := (σ v).toAlgebra
      ∃ y : I → evaluationField v,
        (∀ i, Absolute (σ v) (σ v α) (PowerSeries.map (algebraMap ℚ K) (A.series i)) (y i)) ∧ AlgebraicIndependent K y := by
  let a : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  have an : a ≠ 0 := fun z => nz (congrArg Subtype.val z)
  have initial : InfinitePlace.mk (embed.comp (algebraMap ℚ⟮α⟯ K)) a < 1 := by
    rw [InfinitePlace.apply]
    exact lt
  obtain ⟨v, hv, ind⟩ := CandidateI.AnyBasis.band_independence hS A growth an _ initial hB band
  have compatible : (r.inclusion v).comp (completionEmbedding v) = (σ v).comp (algebraMap ℚ⟮α⟯ K) :=
    RingHom.ext fun x => (extends_r v x).symm
  have point : σ v α = r.inclusion v (completionEmbedding v a) := extends_r v a
  have cont : Continuous (r.inclusion v) := (AddMonoidHomClass.isometry_of_norm (r.inclusion v) (r.norm_eq v)).continuous
  have terms (i : I) : placeTerm (σ v) (σ v α) (PowerSeries.map (algebraMap ℚ K) (A.series i)) = fun n =>
      r.inclusion v (((PowerSeries.coeff n (A.series i) : ℚ) : completion ℚ⟮α⟯ v) * completionEmbedding v a ^ n) := by
    funext n
    rw [placeTerm, PowerSeries.coeff_map, point, map_mul, map_pow, map_ratCast, eq_ratCast, map_ratCast]
  have summable (i : I) := CandidateI.AnyBasis.summable_series A growth an v hv i
  refine ⟨v, ?_, fun i => r.inclusion v (A.value a v i), fun i => ⟨?_, ?_⟩,
    CandidateI.Sections.independent_over_closure v (r.inclusion v) (σ v) (algebraMap ℚ⟮α⟯ K) compatible ind⟩
  · rw [point, r.norm_eq, norm_completionEmbedding]
    exact hv
  · rw [terms i]
    exact (Summable.of_norm (summable i)).hasSum.map (r.inclusion v) cont
  · refine (summable i).congr fun n => ?_
    rw [terms i, r.norm_eq]

end
end CandidateI.Direct
