import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.Endpoints
import ArticleOne.I4DescensoPlaceRank

/-!
Theorem A(3) of an earlier edition of Article I at every complex embedding of `K`, that is at every infinite
place with any embedding of `K` there.

Route. A complex embedding `σ` of `K = ℚ̄ ⊂ ℂ` is `embed ∘ τ` for an automorphism `τ` of `K`.
* `I4Descenso.Specialization.rankAndIdeal` already reduces rank and ideal at an arbitrary
  embedding to algebraic independence of the values of sublists with independent classes.
  `rankAndIdealSub` below is the same proof, asking independence only for sublists of the list.
* For a sublist of polynomial solutions with independent classes, the conjugate list `τ f` is
  again a list of polynomial solutions with independent classes. `Port103.third` (A(3) in the
  given embedding, unconditional) gives algebraic independence of its values at `τ α`, which are
  the values of `f` at `α` in the embedding `σ`.
-/

noncomputable section
open ArticleI MvPolynomial
open scoped Classical

namespace Transport104

/-! ### The automorphism -/

theorem exists_aut (σ : K →+* ℂ) : ∃ τ : K ≃+* K, ∀ a, embed (τ a) = σ a := by
  have mem (a : K) : σ a ∈ algebraicClosure ℚ ℂ := by
    rw [mem_algebraicClosure_iff]
    have ha : IsAlgebraic ℚ a :=
      (IntermediateField.isAlgebraic_iff).mpr (mem_algebraicClosure_iff.mp a.property)
    exact ha.algHom σ.toRatAlgHom
  let τ₀ : K →+* K := σ.codRestrict (algebraicClosure ℚ ℂ) mem
  have bij : Function.Bijective τ₀ :=
    Algebra.IsAlgebraic.algHom_bijective (K := ℚ) τ₀.toRatAlgHom
  exact ⟨RingEquiv.ofBijective τ₀ bij, fun a => rfl⟩

/-! ### Conjugate series -/

variable (τ : K ≃+* K)

theorem conj_symm (f : Series) : PowerSeries.map (τ.symm : K →+* K) (PowerSeries.map (τ : K →+* K) f) = f := by
  ext n; simp [PowerSeries.coeff_map]

theorem conj_V (d : ℕ) (f : Series) : PowerSeries.map (τ : K →+* K) (V d f) = V d (PowerSeries.map (τ : K →+* K) f) := by
  ext n
  simp only [V, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

theorem conj_smul (c : K) (f : Series) :
    PowerSeries.map (τ : K →+* K) (c • f) = τ c • PowerSeries.map (τ : K →+* K) f := by
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C]
  rfl

theorem conj_applyOp (S : Alphabet) (P : MvPolynomial S K) (f : Series) :
    PowerSeries.map (τ : K →+* K) (applyOp S P f) = applyOp S (MvPolynomial.map (τ : K →+* K) P) (PowerSeries.map (τ : K →+* K) f) := by
  unfold applyOp
  rw [MvPolynomial.support_map_of_injective _ τ.injective, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_map, conj_smul, conj_V]
  rfl

theorem conj_polynomialSolution {S : Alphabet} {f : Series} (h : I4Base.PolynomialSolution S f) :
    I4Base.PolynomialSolution S (PowerSeries.map (τ : K →+* K) f) := by
  obtain ⟨hs, hz, P, hP, R, e⟩ := h
  refine ⟨hs, ?_, MvPolynomial.map (τ : K →+* K) P, ?_, R.map (τ : K →+* K), ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hz, map_zero]
  · intro h0
    exact hP (MvPolynomial.map_injective _ τ.injective (h0.trans (map_zero _).symm))
  · rw [← conj_applyOp, e, Polynomial.polynomial_map_coe]

theorem conj_rational {f : Series} (h : f ∈ rational) : PowerSeries.map (τ : K →+* K) f ∈ rational := by
  obtain ⟨N, D, hD, e⟩ := h
  refine ⟨N.map (τ : K →+* K), D.map (τ : K →+* K), ?_, ?_⟩
  · rw [Polynomial.eval_zero_map]
    exact (map_ne_zero _).mpr hD
  · rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, e]

theorem conj_independent {J : Type} [Fintype J] (h : J → Series)
    (li : LinearIndependent K (cl ∘ h)) : LinearIndependent K (cl ∘ fun j => PowerSeries.map (τ : K →+* K) (h j)) := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c hc j
  have mem : (∑ i, c i • PowerSeries.map (τ : K →+* K) (h i)) ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    simpa only [map_sum, map_smul, Function.comp_apply] using hc
  have mem' := conj_rational τ.symm mem
  have eq : PowerSeries.map (τ.symm : K →+* K) (∑ i, c i • PowerSeries.map (τ : K →+* K) (h i)) = ∑ i, τ.symm (c i) • h i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_smul, conj_symm]
  rw [eq] at mem'
  have zero := li (fun i => τ.symm (c i)) (by
    have : cl (∑ i, τ.symm (c i) • h i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr mem'
    simpa only [map_sum, map_smul, Function.comp_apply] using this) j
  simpa using zero

/-- With independent classes, every affine generator is zero. -/
theorem generators_zero {J : Type} [Fintype J] {f : J → Series}
    (li : LinearIndependent K (cl ∘ f)) (α : K) : ∀ p ∈ generators f α, p = 0 := by
  rintro _ ⟨c, k, ⟨N, D, ⟨_, hrep⟩, hDα, hN⟩, rfl⟩
  have mem : (∑ i, c i • f i) ∈ rational := ⟨N, D, by assumption, hrep⟩
  have hc : c = 0 := by
    have := Fintype.linearIndependent_iff.mp li c (by
      have : cl (∑ i, c i • f i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr mem
      simpa only [map_sum, map_smul, Function.comp_apply] using this)
    funext i; exact this i
  subst hc
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_zero] at hrep
  have hN0 : N = 0 := by exact_mod_cast hrep.symm
  subst hN0
  have hk : k = 0 := by
    simp only [Polynomial.eval_zero] at hN
    exact (mul_eq_zero.mp hN.symm).resolve_right hDα
  subst hk
  simp [ArticleI.affine]

/-! ### Values in the embedding σ -/

theorem term_conj (σ : K →+* ℂ) (hτ : ∀ a, embed (τ a) = σ a) (f : Series) (α : K) (n : ℕ) :
    ArticleI.term (PowerSeries.map (τ : K →+* K) f) (embed (τ α)) n = I4Descenso.Specialization.term σ f (σ α) n := by
  simp only [ArticleI.term, I4Descenso.Specialization.term, PowerSeries.coeff_map,
    RingEquiv.coe_toRingHom]
  rw [hτ, hτ]

/-- Algebraic independence, in the embedding `σ`, of the values of polynomial solutions with
independent classes. -/
theorem independentAt [ExternalInput.Logarithms] (σ : K →+* ℂ) (hτ : ∀ a, embed (τ a) = σ a) {T : Alphabet} (hT : PrimeSet T)
    {α : K} (hα : α ≠ 0) (lt : ‖σ α‖ < 1) {J : Type} [Fintype J] (h : J → Series)
    (sol : ∀ j, I4Base.PolynomialSolution T (h j)) (li : LinearIndependent K (cl ∘ h)) :
    I4Descenso.Specialization.IndependentAt σ
      (fun j => I4Descenso.Specialization.value σ (h j) (σ α)) := by
  have disc : InDisc (τ α) := ⟨(map_ne_zero τ).mpr hα, by rw [hτ]; exact lt⟩
  obtain ⟨_, y, hv, hr⟩ := (Port103.third T hT (τ α) disc J (fun j => PowerSeries.map (τ : K →+* K) (h j))
    (fun j => conj_polynomialSolution τ (sol j))).1
  have bot : RingHom.ker (MvPolynomial.aeval y : MvPolynomial J K →ₐ[K] ℂ).toRingHom = ⊥ := by
    rw [hr.2]
    exact Ideal.span_eq_bot.mpr (generators_zero (conj_independent τ h li) (τ α))
  have inj : Function.Injective (fun P : MvPolynomial J K => MvPolynomial.eval₂ embed y P) := by
    intro P Q e
    apply (RingHom.injective_iff_ker_eq_bot _).mpr bot
    simpa [MvPolynomial.aeval_def] using e
  have yv : (fun j => I4Descenso.Specialization.value σ (h j) (σ α)) = y := by
    funext j
    have e : ArticleI.term (PowerSeries.map (τ : K →+* K) (h j)) (embed (τ α)) =
        I4Descenso.Specialization.term σ (h j) (σ α) := funext (term_conj τ σ hτ (h j) α)
    have := hv j
    dsimp only at this
    rw [e] at this
    exact this.tsum_eq
  have hσ : σ = embed.comp (τ : K →+* K) := RingHom.ext fun a => (hτ a).symm
  unfold I4Descenso.Specialization.IndependentAt
  let _ := σ.toAlgebra
  rw [yv, algebraicIndependent_iff_injective_aeval]
  intro P Q e
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra, hσ,
    ← MvPolynomial.eval₂_map, ← MvPolynomial.eval₂_map] at e
  exact MvPolynomial.map_injective _ τ.injective (inj e)

end Transport104

namespace I4Descenso.Specialization
open ArticleI MvPolynomial

variable {ι : Type} [Fintype ι] {E : Type} [NormedField E] [CompleteSpace E]

/-- `rankAndIdeal`, with algebraic independence asked only for sublists of the list. -/
theorem rankAndIdealSub (σ : ArticleI.K →+* E) (f : ι → Series) (fmem : ∀ i, f i ∈ operatorSeries)
    (α : K) (lt : ‖σ α‖ < 1)
    (ind : ∀ (J : Type) [Fintype J] (a : J → ι), Function.Injective a →
      LinearIndependent K (cl ∘ f ∘ a) → IndependentAt σ (fun j => value σ (f (a j)) (σ α))) :
    RankAndIdeal σ f α (fun i => value σ (f i) (σ α)) := by
  let _ := σ.toAlgebra
  let y i := value σ (f i) (σ α)
  have v (i : ι) : HasSum (term σ (f i) (σ α)) (y i) :=
    (operatorConverges σ (fmem i) _ lt).of_norm.hasSum
  have conv (c : ι → K) : Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖) :=
    operatorConverges σ (show (∑ i, c i • f i) ∈ operatorSpace from
      operatorSpace.sum_mem fun i _ => operatorSpace.smul_mem (c i) (fmem i)) _ lt
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ f)
  let : Fintype J := Fintype.ofInjective a inj
  have ai : AlgebraicIndependent K (y ∘ a) := ind J a inj li
  change _ ∧ RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom = _
  constructor
  · rw [fieldReduction σ v conv a span, independentDegree ai, classRank, ← span, finrank_span_eq_card li]
  · exact kernelViaSublist _ y a ai (killsGenerators σ v conv) (basisReduction σ v conv a span)

end I4Descenso.Specialization

namespace Transport104
open ArticleI

/-- **Theorem A(3) at every complex embedding.** For a list of solutions with polynomial
right-hand sides over a finite set of primes, every complex embedding `σ` of `K` and every
`α ≠ 0` with `|σ α| < 1`: the series converge in the disc of `σ`, the values in `σ` have
transcendence degree over `K` equal to the rank of the classes, and their ideal of relations is
generated by the affine relations. The functional statement does not depend on `σ`. -/
theorem thirdAtEmbedding [ExternalInput.Logarithms] {T : Alphabet} (hT : PrimeSet T) (σ : K →+* ℂ) {α : K} (hα : α ≠ 0)
    (lt : ‖σ α‖ < 1) {J : Type} [Fintype J] (f : J → Series)
    (sol : ∀ j, I4Base.PolynomialSolution T (f j)) :
    (∀ j, I4Descenso.Specialization.Converges σ (f j)) ∧
    I4Descenso.Specialization.RankAndIdeal σ f α
      (fun j => I4Descenso.Specialization.value σ (f j) (σ α)) ∧
    R1.functionalDegree f = (classRank f : Cardinal) := by
  obtain ⟨τ, hτ⟩ := exists_aut σ
  have fmem (j : J) : f j ∈ I4Descenso.operatorSeries := ⟨T, I4Base.solution (sol j)⟩
  refine ⟨fun j => I4Descenso.Specialization.operatorConverges σ (fmem j), ?_, ?_⟩
  · exact I4Descenso.Specialization.rankAndIdealSub σ f fmem α lt
      fun I _ a _ li => independentAt τ σ hτ hT hα lt (f ∘ a) (fun j => sol (a j)) li
  · have half : InDisc (1 / 2 : K) := ⟨by norm_num, by
      rw [map_div₀, map_one, map_ofNat]; norm_num⟩
    exact (Port103.third T hT (1 / 2) half J f sol).2

end Transport104
