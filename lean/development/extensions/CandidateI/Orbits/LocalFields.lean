import ArticleOne.I4DescensoFiniteCompletion
import CandidateI.Orbits.Transport
import Mathlib

/-!
# Completed algebraic closures: comparison of places and continuous automorphisms

For a finite place `v` of a number field the field `FiniteEvaluationField v` is the completion of an
algebraic closure of the completion at `v`. This file proves what Corollaries 16.8, 16.9 and 17.3 of
Article I use about these fields.

* `exists_extension`: a ring homomorphism from a dense subring that multiplies `log ‖ ‖` by a constant
  extends by continuity.
* `exists_algebraic_extension`: the same through an algebraic extension, by the uniqueness of the spectral
  norm.
* `algClosed`: `FiniteEvaluationField v` is algebraically closed.
* `exists_place_of_embedding`: an embedding of a number field in an ultrametric field in which some positive
  integer is small has the open unit ball of a finite place.
* `exists_comparison`: every finite place `v` of a number field lies over a place `w` of `ℚ`, and there is a
  continuous homomorphism from the completed algebraic closure at `w` to the one at `v`.
* `exists_conjugate`: if `‖P(x)‖ = ‖P(y)‖` for every polynomial `P` with rational coefficients, a
  continuous endomorphism of the completed algebraic closure at a place of `ℚ` maps `x` to `y`.
-/

set_option autoImplicit false
open ArticleI NumberField I4Descenso Filter Topology IsDedekindDomain
open scoped Classical Valued

namespace CandidateI.Orbits.LocalFields
noncomputable section

section Extension

/-- A homomorphism `j` on a dense subring with `‖j a‖ = ‖a‖ ^ c` extends by continuity. -/
theorem exists_extension {A E F : Type*} [Ring A] [NormedField E] [NormedField F] [CompleteSpace F]
    (i : A →+* E) (dense : DenseRange i) (j : A →+* F) {c : ℝ} (cp : 0 < c)
    (h : ∀ a, ‖j a‖ = ‖i a‖ ^ c) :
    ∃ ι : E →+* F, Continuous ι ∧ (∀ a, ι (i a) = j a) ∧ ∀ x, ‖ι x‖ = ‖x‖ ^ c := by
  let _ : PseudoMetricSpace A := PseudoMetricSpace.induced i inferInstance
  have ue : IsUniformInducing i := ⟨rfl⟩
  have hj : UniformContinuous j := by
    rw [Metric.uniformContinuous_iff]
    intro ε ep
    refine ⟨ε ^ c⁻¹, Real.rpow_pos_of_pos ep _, fun {a b} hab => ?_⟩
    have hab' : ‖i (a - b)‖ < ε ^ c⁻¹ := by
      rw [map_sub, ← dist_eq_norm]
      exact hab
    rw [dist_eq_norm, ← map_sub, h]
    calc ‖i (a - b)‖ ^ c < (ε ^ c⁻¹) ^ c := Real.rpow_lt_rpow (norm_nonneg _) hab' cp
      _ = ε := Real.rpow_inv_rpow ep.le cp.ne'
  let ι := IsDenseInducing.extendRingHom ue dense hj
  have cont : Continuous ι := (uniformContinuous_uniformly_extend ue dense hj).continuous
  have ext (a : A) : ι (i a) = j a := (ue.isDenseInducing dense).extend_eq hj.continuous a
  refine ⟨ι, cont, ext, fun x => ?_⟩
  refine dense.induction_on (p := fun x => ‖ι x‖ = ‖x‖ ^ c) x ?_ fun a => ?_
  · exact isClosed_eq cont.norm (continuous_norm.rpow_const fun _ => Or.inr cp.le)
  · rw [ext, h]

/-- A homomorphism `j` of a complete ultrametric field with `‖j a‖ = ‖a‖ ^ c` extends to an algebraic
extension with the same relation for the spectral norm. -/
theorem exists_algebraic_extension {k L F : Type*} [NontriviallyNormedField k] [CompleteSpace k]
    [IsUltrametricDist k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] [NormedField F]
    [IsAlgClosed F] [IsUltrametricDist F] (j : k →+* F) {c : ℝ} (cp : 0 < c)
    (h : ∀ a, ‖j a‖ = ‖a‖ ^ c) :
    ∃ J : L →+* F, (∀ a, J (algebraMap k L a) = j a) ∧ ∀ x, ‖J x‖ = spectralNorm k L x ^ c := by
  let _ := j.toAlgebra
  let J : L →ₐ[k] F := IsAlgClosed.lift
  let f : AbsoluteValue L ℝ :=
    { toFun := fun x => ‖J x‖ ^ c⁻¹
      map_mul' := fun x y => by
        rw [map_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      nonneg' := fun x => Real.rpow_nonneg (norm_nonneg _) _
      eq_zero' := fun x => by
        rw [Real.rpow_eq_zero (norm_nonneg _) (inv_pos.mpr cp).ne', norm_eq_zero, map_eq_zero]
      add_le' := fun x y => by
        have ci : 0 ≤ c⁻¹ := (inv_pos.mpr cp).le
        have hx := Real.rpow_nonneg (norm_nonneg (J x)) c⁻¹
        have hy := Real.rpow_nonneg (norm_nonneg (J y)) c⁻¹
        have m : ‖J (x + y)‖ ≤ max ‖J x‖ ‖J y‖ := by
          rw [map_add]
          exact IsUltrametricDist.norm_add_le_max _ _
        rcases max_choice ‖J x‖ ‖J y‖ with e | e <;> rw [e] at m
        · exact (Real.rpow_le_rpow (norm_nonneg _) m ci).trans (le_add_of_nonneg_right hy)
        · exact (Real.rpow_le_rpow (norm_nonneg _) m ci).trans (le_add_of_nonneg_left hx) }
  have ext (a : k) : f (algebraMap k L a) = ‖a‖ := by
    change ‖J (algebraMap k L a)‖ ^ c⁻¹ = ‖a‖
    rw [J.commutes]
    change ‖j a‖ ^ c⁻¹ = ‖a‖
    rw [h, Real.rpow_rpow_inv (norm_nonneg _) cp.ne']
  refine ⟨J.toRingHom, J.commutes, fun x => ?_⟩
  rw [← spectralNorm_unique_field_norm_ext (K := k) (f := f) ext x]
  exact (Real.rpow_inv_rpow (norm_nonneg _) cp.ne').symm

end Extension

section Rational
variable {L : Type} [Field L] [NumberField L]

/-- The restriction of a finite place to `ℚ`. -/
def restrict (v : FinitePlace L) : AbsoluteValue ℚ ℝ := v.1.comp (algebraMap ℚ L).injective

theorem restrict_apply (v : FinitePlace L) (q : ℚ) : restrict v q = v (algebraMap ℚ L q) := rfl

theorem natCast_le_one (v : FinitePlace L) (n : ℕ) : v (n : L) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact HeightOneSpectrum.adicAbv_natCast_le_one _ _ n

theorem exists_small (v : FinitePlace L) : ∃ n : ℕ, n ≠ 0 ∧ v (n : L) < 1 := by
  refine ⟨Ideal.absNorm v.maximalIdeal.asIdeal,
    (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne', ?_⟩
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 L) L),
    FinitePlace.norm_lt_one_iff_mem]
  exact Ideal.absNorm_mem _

/-- Ostrowski: a finite place restricts to a `p`-adic absolute value, up to equivalence. -/
theorem exists_padic (v : FinitePlace L) :
    ∃ (p : ℕ) (_ : Fact p.Prime), (restrict v).IsEquiv (Rat.AbsoluteValue.padic p) := by
  have nontrivial : (restrict v).IsNontrivial := by
    obtain ⟨n, nz, small⟩ := exists_small v
    refine ⟨n, Nat.cast_ne_zero.mpr nz, ?_⟩
    rw [restrict_apply, map_natCast]
    exact small.ne
  have bounded (n : ℕ) : restrict v n ≤ 1 := by
    rw [restrict_apply, map_natCast]
    exact natCast_le_one v n
  exact (Rat.AbsoluteValue.equiv_padic_of_bounded nontrivial bounded).exists

/-- There is a finite place of `ℚ` over every prime. -/
theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ w : FinitePlace ℚ, w (p : ℚ) < 1 := by
  let H : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have gen : Rat.HeightOneSpectrum.natGenerator H = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
  have mem : ((p : ℕ) : 𝓞 ℚ) ∈ H.asIdeal := by
    have h := (Rat.HeightOneSpectrum.natGenerator_dvd_iff H (n := p)).mp (by rw [gen])
    rw [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))] at h
    exact Ideal.apply_mem_of_equiv_iff.mp h
  refine ⟨FinitePlace.mk H, ?_⟩
  rw [FinitePlace.mk_apply, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_lt_one_iff_mem]
  exact mem

/-- A finite place `v` and a place `w` of `ℚ` that are small at the same prime are related by a power. -/
theorem exists_rpow (v : FinitePlace L) (w : FinitePlace ℚ) {p : ℕ} [Fact p.Prime]
    (hv : v (p : L) < 1) (hw : w (p : ℚ) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, v (algebraMap ℚ L q) = w q ^ c := by
  have same {M : Type} [Field M] [NumberField M] (u : FinitePlace M) (hu : u (p : M) < 1) :
      (restrict u).IsEquiv (Rat.AbsoluteValue.padic p) := by
    obtain ⟨p', hp', e⟩ := exists_padic u
    by_cases h : p' = p
    · subst h
      exact e
    · exfalso
      have small : restrict u p < 1 := by
        rw [restrict_apply, map_natCast]
        exact hu
      have small' := e.lt_one_iff.mp small
      rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_of_prime_of_ne h] at small'
      norm_num at small'
  obtain ⟨c, cp, h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp ((same w hw).trans (same v hv).symm)
  exact ⟨c, cp, fun q => (congrFun h q).symm⟩

theorem exists_prime (v : FinitePlace L) : ∃ p : ℕ, p.Prime ∧ v (p : L) < 1 := by
  obtain ⟨p, hp, e⟩ := exists_padic v
  refine ⟨p, hp.out, ?_⟩
  have h : Rat.AbsoluteValue.padic p (p : ℚ) < 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_p_lt_one hp.out.one_lt
  have h' := e.lt_one_iff.mpr h
  rwa [restrict_apply, map_natCast] at h'

end Rational

section Center
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

theorem mem_integer {x : E} : x ∈ (NormedField.valuation (K := E)).integer ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

/-- Integral elements of an ultrametric field have norm at most one. -/
theorem norm_le_one_of_isIntegral {x : E} (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  let v := NormedField.valuation (K := E)
  have int : IsIntegral v.integer x := h.tower_top
  exact mem_integer.mp ((Valuation.integer.integers v).mem_of_integral int)

variable {L : Type} [Field L] [NumberField L]

/-- An embedding of a number field in an ultrametric field in which some positive integer has norm less than
one has the open unit ball of a finite place. -/
theorem exists_place_of_embedding (f : L →+* E) (small : ∃ n : ℕ, n ≠ 0 ∧ ‖(n : E)‖ < 1) :
    ∃ v : FinitePlace L, ∀ x, ‖f x‖ < 1 ↔ v x < 1 := by
  have le (a : 𝓞 L) : ‖f (algebraMap (𝓞 L) L a)‖ ≤ 1 :=
    norm_le_one_of_isIntegral ((RingOfIntegers.isIntegral_coe a).map f.toIntAlgHom)
  let P : Ideal (𝓞 L) :=
    { carrier := {a | ‖f (algebraMap (𝓞 L) L a)‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖f (algebraMap (𝓞 L) L (a + b))‖ < 1
        rw [map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        change ‖f (algebraMap (𝓞 L) L 0)‖ < 1
        rw [map_zero, map_zero, norm_zero]
        exact one_pos
      smul_mem' := fun c a ha => by
        change ‖f (algebraMap (𝓞 L) L (c * a))‖ < 1
        rw [map_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (le c)).trans_lt ha }
  have mem (a : 𝓞 L) : a ∈ P ↔ ‖f (algebraMap (𝓞 L) L a)‖ < 1 := Iff.rfl
  have unit {a : 𝓞 L} (h : a ∉ P) : ‖f (algebraMap (𝓞 L) L a)‖ = 1 :=
    le_antisymm (le a) (not_lt.mp fun lt => h ((mem a).mpr lt))
  have prime : P.IsPrime := by
    refine ⟨fun top => ?_, fun {a b} hab => ?_⟩
    · have one : (1 : 𝓞 L) ∈ P := top ▸ Submodule.mem_top
      rw [mem, map_one, map_one, norm_one] at one
      exact lt_irrefl _ one
    · by_contra no
      obtain ⟨ha, hb⟩ := not_or.mp no
      rw [mem, map_mul, map_mul, norm_mul, unit ha, unit hb, one_mul] at hab
      exact lt_irrefl _ hab
  have nonzero : P ≠ ⊥ := by
    obtain ⟨n, nz, hn⟩ := small
    intro bot
    have hP : ((n : ℕ) : 𝓞 L) ∈ P := by
      rw [mem, map_natCast, map_natCast]
      exact hn
    rw [bot, Ideal.mem_bot] at hP
    exact nz (Nat.cast_eq_zero.mp hP)
  let H : HeightOneSpectrum (𝓞 L) := ⟨P, prime, nonzero⟩
  have mem' (a : 𝓞 L) : FinitePlace.mk H (algebraMap (𝓞 L) L a) < 1 ↔ a ∈ P := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_lt_one_iff_mem]
  have le' (a : 𝓞 L) : FinitePlace.mk H (algebraMap (𝓞 L) L a) ≤ 1 := by
    rw [FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one L H a
  have unit' {a : 𝓞 L} (h : a ∉ P) : FinitePlace.mk H (algebraMap (𝓞 L) L a) = 1 :=
    le_antisymm (le' a) (not_lt.mp fun lt => h ((mem' a).mp lt))
  refine ⟨FinitePlace.mk H, fun x => ?_⟩
  obtain ⟨n, d, h | h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq H x
  · have e1 := congrArg (fun y => ‖f y‖) h
    have e2 := congrArg (FinitePlace.mk H) h
    simp only [map_mul, norm_mul] at e1 e2
    rw [unit d.2, mul_one] at e1
    rw [unit' d.2, mul_one] at e2
    rw [e1, e2, ← mem, mem']
  · have e1 := congrArg (fun y => ‖f y‖) h
    have e2 := congrArg (FinitePlace.mk H) h
    simp only [map_mul, norm_mul] at e1 e2
    rw [unit d.2] at e1
    rw [unit' d.2] at e2
    constructor
    · intro lt
      exact absurd e1 ((mul_le_of_le_one_right (norm_nonneg _) (le n)).trans_lt lt).ne
    · intro lt
      exact absurd e2 ((mul_le_of_le_one_right (apply_nonneg _ _) (le' n)).trans_lt lt).ne

/-- A finite place is determined by the integers that are small at it. -/
theorem place_ext (v v' : FinitePlace L)
    (h : ∀ a : 𝓞 L, v (algebraMap (𝓞 L) L a) < 1 ↔ v' (algebraMap (𝓞 L) L a) < 1) : v = v' := by
  rw [← FinitePlace.maximalIdeal_inj]
  refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  rw [← FinitePlace.norm_lt_one_iff_mem L, ← FinitePlace.norm_lt_one_iff_mem L,
    FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_eq]
  exact h a

/-- Two embeddings of a number field in an ultrametric field give equal norms when they have the same small
integers. -/
theorem norm_eq_of_small (f g : L →+* E) (small : ∃ n : ℕ, n ≠ 0 ∧ ‖(n : E)‖ < 1)
    (h : ∀ a : 𝓞 L, ‖f (algebraMap (𝓞 L) L a)‖ < 1 ↔ ‖g (algebraMap (𝓞 L) L a)‖ < 1) (x : L) :
    ‖f x‖ = ‖g x‖ := by
  obtain ⟨v, hv⟩ := exists_place_of_embedding f small
  obtain ⟨v', hv'⟩ := exists_place_of_embedding g small
  obtain rfl : v = v' := place_ext v v' fun a => by rw [← hv, ← hv', h]
  let N (f : L →+* E) : AbsoluteValue L ℝ := (NormedField.toAbsoluteValue E).comp f.injective
  have read (f : L →+* E) (x : L) : N f x = ‖f x‖ := rfl
  have equiv : (N f).IsEquiv (N g) :=
    AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun x : L => by rw [read f, read g, hv, hv']
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp equiv
  have pow (x : L) : ‖f x‖ ^ c = ‖g x‖ := congrFun hc x
  obtain ⟨n, nz, hn⟩ := small
  have base := pow n
  rw [map_natCast, map_natCast] at base
  have : CharZero E := charZero_of_injective_ringHom f.injective
  have pos : 0 < ‖(n : E)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr nz)
  have one : c = 1 :=
    (Real.rpow_right_inj pos hn.ne).mp (base.trans (Real.rpow_one _).symm)
  rw [← pow x, one, Real.rpow_one]

end Center

section Completed
variable {L : Type} [Field L] [NumberField L]

/-- The embedding of the number field in the completed algebraic closure is isometric. -/
theorem norm_embedding (v : FinitePlace L) (x : L) :
    ‖finiteInclusion v (completionEmbedding (.inr v) x)‖ = v x := by
  rw [norm_finiteInclusion]
  exact FinitePlace.norm_embedding_eq v x

theorem norm_natCast (v : FinitePlace L) (n : ℕ) : ‖(n : FiniteEvaluationField v)‖ = v (n : L) := by
  rw [← norm_embedding, map_natCast, map_natCast]

instance ultrametric (v : FinitePlace L) : IsUltrametricDist (FiniteEvaluationField v) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n => by
    rw [norm_natCast]
    exact natCast_le_one v n

instance charZero (v : FinitePlace L) : CharZero (FiniteEvaluationField v) :=
  charZero_of_injective_ringHom ((finiteInclusion v).comp (completionEmbedding (.inr v))).injective

instance algebraicClosed (v : FinitePlace L) : IsAlgClosed (FiniteAlgebraic v) := by
  unfold FiniteAlgebraic
  infer_instance

/-- The completed algebraic closure at a finite place is algebraically closed. -/
instance algClosed (v : FinitePlace L) : IsAlgClosed (FiniteEvaluationField v) := by
  let _ : NontriviallyNormedField (FiniteEvaluationField v) :=
    { (inferInstance : NormedField (FiniteEvaluationField v)) with
      non_trivial := by
        obtain ⟨n, nz, small⟩ := exists_small v
        refine ⟨((n : FiniteEvaluationField v))⁻¹, ?_⟩
        have pos : 0 < ‖(n : FiniteEvaluationField v)‖ :=
          norm_pos_iff.mpr (Nat.cast_ne_zero.mpr nz)
        rw [norm_inv]
        exact (one_lt_inv₀ pos).mpr ((norm_natCast v n).trans_lt small) }
  let _ : Algebra (FiniteAlgebraic v) (FiniteEvaluationField v) :=
    (UniformSpace.Completion.coeRingHom : FiniteAlgebraic v →+* FiniteEvaluationField v).toAlgebra
  exact IsAlgClosed.of_denseRange (K := FiniteAlgebraic v) UniformSpace.Completion.denseRange_coe

/-- Every finite place lies over a place of `ℚ`, with a continuous homomorphism between the completed
algebraic closures. -/
theorem exists_comparison (v : FinitePlace L) :
    ∃ (w : FinitePlace ℚ) (ι : FiniteEvaluationField w →+* FiniteEvaluationField v) (c : ℝ),
      0 < c ∧ Continuous ι ∧ ∀ x, ‖ι x‖ = ‖x‖ ^ c := by
  obtain ⟨p, hp, small⟩ := exists_prime v
  obtain ⟨w, hw⟩ := exists_place hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, cp, h⟩ := exists_rpow v w small hw
  obtain ⟨j, _, _, hj⟩ := exists_extension
    (algebraMap ℚ (w.maximalIdeal.adicCompletion ℚ))
    (HeightOneSpectrum.denseRange_algebraMap ℚ w.maximalIdeal)
    (((finiteInclusion v).comp (completionEmbedding (.inr v))).comp (algebraMap ℚ L)) cp
    (fun q => by
      change ‖finiteInclusion v (completionEmbedding (.inr v) (algebraMap ℚ L q))‖ =
        ‖FinitePlace.embedding w.maximalIdeal q‖ ^ c
      rw [norm_embedding, h, FinitePlace.norm_embedding_eq])
  obtain ⟨J, _, hJ⟩ := exists_algebraic_extension
    (L := AlgebraicClosure (w.maximalIdeal.adicCompletion ℚ)) j cp hj
  obtain ⟨ι, cont, _, hι⟩ := exists_extension
    (UniformSpace.Completion.coeRingHom : FiniteAlgebraic w →+* FiniteEvaluationField w)
    UniformSpace.Completion.denseRange_coe J cp
    (fun x => (hJ x).trans (congrArg (· ^ c) (UniformSpace.Completion.norm_coe x).symm))
  exact ⟨w, ι, c, cp, cont, hι⟩

/-- An automorphism of the algebraic closure over the completion extends to the completed algebraic
closure. -/
theorem exists_automorphism (w : FinitePlace L)
    (ψ : Gal(AlgebraicClosure (w.maximalIdeal.adicCompletion L)/(w.maximalIdeal.adicCompletion L))) :
    ∃ τ : FiniteEvaluationField w →+* FiniteEvaluationField w, Continuous τ ∧ (∀ z, ‖τ z‖ = ‖z‖) ∧
      ∀ x : FiniteAlgebraic w,
        τ (x : FiniteEvaluationField w) =
          (UniformSpace.Completion.coeRingHom : FiniteAlgebraic w →+* FiniteEvaluationField w) (ψ x) := by
  obtain ⟨τ, cont, ext, norm⟩ := exists_extension
    (UniformSpace.Completion.coeRingHom : FiniteAlgebraic w →+* FiniteEvaluationField w)
    UniformSpace.Completion.denseRange_coe
    ((UniformSpace.Completion.coeRingHom : FiniteAlgebraic w →+* FiniteEvaluationField w).comp
      (ψ : AlgebraicClosure (w.maximalIdeal.adicCompletion L) →+*
        AlgebraicClosure (w.maximalIdeal.adicCompletion L))) one_pos
    (fun x => by
      rw [Real.rpow_one]
      have e : ‖(show FiniteAlgebraic w from ψ x)‖ = ‖(show FiniteAlgebraic w from x)‖ :=
        (spectralNorm_eq_of_equiv ψ x).symm
      exact ((UniformSpace.Completion.norm_coe (E := FiniteAlgebraic w) (ψ x)).trans e).trans
        (UniformSpace.Completion.norm_coe (E := FiniteAlgebraic w) x).symm)
  exact ⟨τ, cont, fun z => by rw [norm, Real.rpow_one], ext⟩

instance charZero_finiteAlgebraic (w : FinitePlace L) : CharZero (FiniteAlgebraic w) :=
  charZero_of_injective_ringHom
    ((finiteAlgebraicInclusion w).comp (completionEmbedding (.inr w))).injective

/-- Two algebraic elements over the completion at a place of `ℚ` are conjugate when rational polynomials
have equal norms at them. -/
theorem exists_conjugation (w : FinitePlace ℚ) (x y : FiniteAlgebraic w)
    (h : ∀ P : Polynomial ℚ, ‖P.eval₂ (algebraMap ℚ (FiniteAlgebraic w)) x‖ =
      ‖P.eval₂ (algebraMap ℚ (FiniteAlgebraic w)) y‖) :
    ∃ ψ : Gal(AlgebraicClosure (w.maximalIdeal.adicCompletion ℚ)/(w.maximalIdeal.adicCompletion ℚ)),
      ψ x = y := by
  let k := w.maximalIdeal.adicCompletion ℚ
  let a : k →+* FiniteAlgebraic w := algebraMap k (AlgebraicClosure k)
  have iso : Isometry a := AddMonoidHomClass.isometry_of_norm a (norm_finiteAlgebraicInclusion w)
  have sums (n : ℕ) (c : Fin n → k) : ‖∑ i, a (c i) * x ^ (i : ℕ)‖ = ‖∑ i, a (c i) * y ^ (i : ℕ)‖ := by
    have dense : DenseRange (Pi.map fun _ : Fin n => (algebraMap ℚ k : ℚ → k)) :=
      DenseRange.piMap fun _ => HeightOneSpectrum.denseRange_algebraMap ℚ w.maximalIdeal
    refine dense.induction_on
      (p := fun c => ‖∑ i, a (c i) * x ^ (i : ℕ)‖ = ‖∑ i, a (c i) * y ^ (i : ℕ)‖) c ?_ fun q => ?_
    · have cont (z : FiniteAlgebraic w) :
          Continuous fun c : Fin n → k => ‖∑ i, a (c i) * z ^ (i : ℕ)‖ :=
        (continuous_finsetSum _ fun i _ =>
          (iso.continuous.comp (continuous_apply i)).mul continuous_const).norm
      exact isClosed_eq (cont x) (cont y)
    · have rat (z : FiniteAlgebraic w) :
          ∑ i, a (Pi.map (fun _ : Fin n => (algebraMap ℚ k : ℚ → k)) q i) * z ^ (i : ℕ) =
            (∑ i : Fin n, Polynomial.C (q i) * Polynomial.X ^ (i : ℕ)).eval₂
              (algebraMap ℚ (FiniteAlgebraic w)) z := by
        rw [Polynomial.eval₂_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
        exact congrArg (· * z ^ (i : ℕ))
          (RingHom.congr_fun (Subsingleton.elim (a.comp (algebraMap ℚ k)) (algebraMap ℚ _)) (q i))
      rw [rat, rat]
      exact h _
  have all (P : Polynomial k) : ‖P.eval₂ a x‖ = ‖P.eval₂ a y‖ := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.sum_range, Finset.sum_range]
    exact sums _ fun i => P.coeff i
  let x' : AlgebraicClosure k := x
  let y' : AlgebraicClosure k := y
  have root : Polynomial.aeval y' (minpoly k x') = 0 := by
    have e := all (minpoly k x')
    rw [show (minpoly k x').eval₂ a x = 0 from minpoly.aeval k x', norm_zero] at e
    exact norm_eq_zero.mp e.symm
  have int : IsIntegral k x' := Algebra.IsIntegral.isIntegral x'
  have conj : IsConjRoot k y' x' :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible int) root (minpoly.monic int)).symm
  exact isConjRoot_iff_exists_algEquiv.mp conj

/-- If rational polynomials have equal norms at `σ x` and `σ y`, a continuous endomorphism of the completed
algebraic closure at a place of `ℚ` maps `σ x` to `σ y`. -/
theorem exists_conjugate (w : FinitePlace ℚ) (σ : K →+* FiniteEvaluationField w) (x y : K)
    (h : ∀ P : Polynomial ℚ, ‖σ (P.eval₂ (algebraMap ℚ K) x)‖ = ‖σ (P.eval₂ (algebraMap ℚ K) y)‖) :
    ∃ τ : FiniteEvaluationField w →+* FiniteEvaluationField w, Continuous τ ∧ τ (σ x) = σ y := by
  let c : FiniteAlgebraic w →+* FiniteEvaluationField w := UniformSpace.Completion.coeRingHom
  obtain ⟨σ₁, _⟩ := extendCoefficientEmbedding (algebraMap ℚ K)
    ((finiteAlgebraicInclusion w).comp (completionEmbedding (.inr w)))
  obtain ⟨τ₀, h₀⟩ := Transport.exists_relabel (c.comp σ₁) σ
  let σ₀ : K →+* FiniteAlgebraic w := σ₁.comp τ₀.toRingHom
  have read (z : K) : σ z = c (σ₀ z) := (DFunLike.congr_fun h₀ z).symm
  have eq (P : Polynomial ℚ) (z : K) : ‖P.eval₂ (algebraMap ℚ (FiniteAlgebraic w)) (σ₀ z)‖ =
      ‖σ (P.eval₂ (algebraMap ℚ K) z)‖ := by
    rw [read, Polynomial.hom_eval₂, Subsingleton.elim (σ₀.comp (algebraMap ℚ K)) (algebraMap ℚ _)]
    exact (UniformSpace.Completion.norm_coe _).symm
  obtain ⟨ψ, hψ⟩ := exists_conjugation w (σ₀ x) (σ₀ y) fun P => by rw [eq, eq, h]
  obtain ⟨τ, cont, _, ext⟩ := exists_automorphism w ψ
  refine ⟨τ, cont, ?_⟩
  rw [read, read]
  exact (ext (σ₀ x)).trans (congrArg c hψ)

end Completed
end
end CandidateI.Orbits.LocalFields
