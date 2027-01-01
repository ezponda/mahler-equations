import CandidateI.ValuePlaceZerosChain
import CandidateI.ValuePlaceIndep
import ArticleOne.BArticle
import ArticleOne.I4DescensoPlaceRank
import ArticleOne.I4ContactoEval

/-!
# Theorem B at a contracting place (Article I, Corollary 15.4, label `valfinite`)

Everything in the proof of Theorem B that comes after the independence of integral weights, over a
field map `φ : K →+* Ω` into a complete normed field instead of the inclusion of `K` in `ℂ`.

The independence of integral weights is `IntegralIndependentAt Ω` (`ValuePlaceIndepDefs`), the
statement of `I6B.integral_independent` over `φ`. It is a hypothesis `T` of the general theorems
below. For the finite places it is `integralIndependentAt_finite` (`ValuePlaceIndep`); for `Ω = ℂ` it
is proved here (`integralIndependentAt_complex`) from the stable theorem, for every `φ : K →+* ℂ`.

* `weight_converges`: the series of a weight converges absolutely in the open unit disc of `Ω`.
* `aff_independent`, `normalized_independent`, `independent_values`, `rank_ideal`, `affines_eq`,
  `theorem_B_at`: the theorems of `ArticleOne/BTransfer`, `BEnlarge`, `BConclusion`, `BArticle`.
* `valfinite_of_integral`: Corollary 15.4 for one place, from the finite case of
  `IntegralIndependentAt`.
* `corollary_15_4`: Corollary 15.4, without that hypothesis.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.ValuePlace
open ArticleI ArticleI.Manuscript I4Base I6B MvPolynomial
open I4Descenso.Specialization renaming term → pterm
open I4Descenso NumberField
open scoped Classical

section General
variable {Ω : Type} [NormedField Ω] {S : Alphabet} {M b D : ℕ} {α : K}

/-! ### Absolute convergence -/

/-- The sum of the norms of the coefficients of `P` in `Ω`. -/
def pmass (φ : K →+* Ω) (P : MvPolynomial S K) : ℝ := ∑ m ∈ P.support, ‖φ (P.coeff m)‖

theorem pmass_nonneg (φ : K →+* Ω) (P : MvPolynomial S K) : 0 ≤ pmass φ P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem place_poly_bound (φ : K →+* Ω) (P : MvPolynomial S K) (l : P.totalDegree ≤ D)
    {n : ℕ} (p : 0 < n) :
    ‖φ (eval (fun g : S => (ν n g : K)) P)‖ ≤ pmass φ P * (n : ℝ)^D := by
  rw [eval_eq,map_sum,pmass,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [map_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [map_prod,norm_prod]
  calc
    _ ≤ ∏ i ∈ m.support, (n : ℝ) ^ m i := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [map_pow,map_natCast,norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((Nat.norm_cast_le _).trans ?_) _
      rw [norm_one,mul_one]
      exact_mod_cast (show ν n i ≤ n from (padicValNat_le_nat_log n).trans (Nat.log_le_self _ _))
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n from p)) ((le_totalDegree hm).trans l)

theorem place_growth (φ : K →+* Ω) (a : Weight S M b D) (n : ℕ) :
    ‖φ (a.seq n)‖ ≤ (∑ r, ∑ τ, pmass φ (a.A r τ)) * (n : ℝ)^D := by
  by_cases z : n = 0
  · have H : 0 ≤ ∑ r, ∑ τ, pmass φ (a.A r τ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pmass_nonneg φ _
    rw [Weight.seq,ite_eq_left z,map_zero,norm_zero]
    positivity
  have bound (r τ) : pmass φ (a.A r τ) ≤ ∑ r, ∑ τ, pmass φ (a.A r τ) := by
    exact (Finset.single_le_sum (f := fun t => pmass φ (a.A r t)) (fun _ _ => pmass_nonneg φ _)
      (Finset.mem_univ τ)).trans (Finset.single_le_sum (f := fun j => ∑ t, pmass φ (a.A j t))
        (fun _ _ => Finset.sum_nonneg fun _ _ => pmass_nonneg φ _) (Finset.mem_univ r))
  rw [Weight.seq,ite_eq_right z]
  exact (place_poly_bound φ _ (a.bound _ _) (Nat.pos_of_ne_zero z)).trans
    (mul_le_mul_of_nonneg_right (bound _ _) (by positivity))

/-- The series of a weight converges absolutely in the open unit disc of `Ω`. -/
theorem weight_converges (φ : K →+* Ω) (a : Weight S M b D) (z : Ω) (hz : ‖z‖ < 1) :
    Summable (fun n => ‖pterm φ (PowerSeries.mk a.seq) z n‖) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one D
    (show ‖‖z‖‖ < 1 by simpa using hz)).mul_left (∑ r, ∑ τ, pmass φ (a.A r τ))
  apply Summable.of_norm_bounded h
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _),pterm,PowerSeries.coeff_mk,norm_mul,norm_pow,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (place_growth φ a n) (by positivity)

theorem combination_converges {I : Type} [Fintype I] {f : I → Series} (φ : K →+* Ω) {z : Ω}
    (h : ∀ i, Summable (fun n => ‖pterm φ (f i) z n‖)) (c : I → K) :
    Summable (fun n => ‖pterm φ (∑ i, c i • f i) z n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_sum (s := Finset.univ) fun i _ => (h i).mul_left ‖φ (c i)‖)
  have E : pterm φ (∑ i, c i • f i) z n = ∑ i, φ (c i) * pterm φ (f i) z n := by
    simp only [pterm,map_sum,PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul,map_mul,
      Finset.sum_mul,mul_assoc]
  rw [E]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le _ _)

/-! ### From integral weights to all weights -/

theorem aff_independent {I J : Type} [Fintype J] (φ : K →+* Ω) (A : I → J → K) (c : I → K)
    (li : LinearIndependent K A) (x : I → Ω) (y : J → Ω)
    (ai : @AlgebraicIndependent J K Ω y _ _ φ.toAlgebra)
    (eq : ∀ i, x i = φ (c i) + ∑ j, φ (A i j)*y j) :
    @AlgebraicIndependent I K Ω x _ _ φ.toAlgebra := by
  let _ : Algebra K Ω := φ.toAlgebra
  have am (k : K) : algebraMap K Ω k = φ k := rfl
  rw [algebraicIndependent_iff_injective_aeval] at ai ⊢
  have E : (aeval y : MvPolynomial J K →ₐ[K] Ω).comp (bind₁ (I6B.affine A c)) = aeval x := by
    ext i
    simp [I6B.affine,eq,am]
  rw [← E]
  exact ai.comp (affine_inj A c li)

variable [CompleteSpace Ω] {I : Type} [Fintype I]

theorem normalized_independent (T : IntegralIndependentAt Ω) (φ : K →+* Ω) {e : S → ℕ}
    (a : I → Weight S M b D) (hs : Bases S) (many : 2 ≤ S.card)
    (hm : 0 < M) (hb : 0 < b) (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (ha : PDisc φ α) (x : I → Ω) (vx : PValues φ (series a) α x) :
    @AlgebraicIndependent I K Ω x _ _ φ.toAlgebra := by
  obtain ⟨J,fin,v,int,li,p⟩ := integral_basis a hs norm
  choose A H using p
  let y := fun j => I4Descenso.Specialization.value φ (series v j) (φ α)
  have vy : PValues φ (series v) α y := fun j => (weight_converges φ (v j) _ ha.2).of_norm.hasSum
  have ai := T φ v hs many hm hb norm li int ha y vy
  have E (i : I) : ∑ j, A i j • periods.mkQ (v j).seq = periods.mkQ (a i).seq := by
    rw [← sub_eq_zero,← neg_eq_zero,neg_sub]
    simp only [← map_smul,← map_sum,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero periods).mpr
    change Periodic _
    refine ⟨M,hm,?_⟩
    simpa [HasPeriod,Nat.ModEq] using H i
  have la : LinearIndependent K A := by
    rw [Fintype.linearIndependent_iff]
    intro c z
    apply Fintype.linearIndependent_iff.mp ((quotient_indep a).mpr ind) c
    simp_rw [← E,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_smul]
    have Z := congrFun z j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at Z
    rw [Z,zero_smul]
  have C (i : I) : ∃ c : K, x i = φ c + ∑ j, φ (A i j)*y j := by
    have r := periodic_rep hm (H i)
    have nz := q_nonzero ha hm
    let P := PowerSeries.trunc (M+1) (PowerSeries.mk (fun n =>
      (a i).seq n - ∑ j, A i j * (v j).seq n) * (1-PowerSeries.X^M))
    refine ⟨P.eval α / (1-α^M),sub_eq_iff_eq_add.mp ?_⟩
    apply regularSum_place (φ := φ)
      (f := PowerSeries.mk (fun n => (a i).seq n - ∑ j, A i j * (v j).seq n))
      (r := α) ⟨P,_,r,by simpa using nz,by simp [div_mul_cancel₀ _ nz]⟩
    apply ((vx i).sub (I4Descenso.Specialization.linearSum φ vy (A i))).congr
    intro n
    simp [series,pterm,PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul,sub_mul,Finset.sum_mul]
  choose c hc using C
  exact aff_independent φ A c la x y ai hc

theorem independent_values (T : IntegralIndependentAt Ω) (φ : K →+* Ω)
    (a : I → Weight S M b D) (hs : Bases S)
    (hm : 0 < M) (hb : 0 < b) (ind : Independent (fun i => (a i).seq))
    (ha : PDisc φ α) (x : I → Ω) (vx : PValues φ (series a) α x) :
    @AlgebraicIndependent I K Ω x _ _ φ.toAlgebra := by
  obtain ⟨T₁,st,ht,ct⟩ := insert_base hs
  obtain ⟨U,tu,hu,cu⟩ := insert_base ht
  obtain ⟨L,r,pl,dv,norm,_⟩ := normalize hu hm
  let v := fun i => ((a i).enlarge (st.trans tu)).refineMod pl
  have E (i : I) : (v i).seq = (a i).seq := by
    rw [show v i = _ from rfl,Weight.refine_seq _ pl dv,Weight.enlarge_seq]
  apply normalized_independent T φ v hu (by omega) pl hb norm _ ha x
  · rw [show series v = series a by funext i; simp [series,E]]; exact vx
  simp only [E]; exact ind

/-! ### Rank and ideal -/

theorem rank_ideal (T : IntegralIndependentAt Ω) (φ : K →+* Ω)
    (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (ha : PDisc φ α) (y : I → Ω) (v : PValues φ (series a) α y) :
    I4Descenso.Specialization.RankAndIdeal φ (series a) α y := by
  let _ : Algebra K Ω := φ.toAlgebra
  have conv (c : I → K) : Summable (fun n => ‖pterm φ (∑ i, c i • series a i) (φ α) n‖) :=
    combination_converges φ (fun i => weight_converges φ (a i) _ ha.2) c
  obtain ⟨J,g,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ series a)
  let _ : Fintype J := Fintype.ofInjective g inj
  have ai : AlgebraicIndependent K (y ∘ g) := by
    apply independent_values T φ (a ∘ g) hs hm hb _ ha _ (fun j => v (g j))
    intro c p
    exact Fintype.linearIndependent_iff.mp li c ((class_zero (a ∘ g) hs hm hb c).mpr p)
  constructor
  · rw [I4Descenso.Specialization.fieldReduction φ v conv g span,independentDegree ai,classRank,
      ← span,finrank_span_eq_card li]
  exact I4Descenso.Specialization.kernelViaSublist _ y g ai
    (I4Descenso.Specialization.killsGenerators φ v conv)
    (I4Descenso.Specialization.basisReduction φ v conv g span)

/-- The affine relations of Theorem B, with the values taken in `Ω`. -/
def place_affines {Ω : Type} [NormedField Ω] {I : Type} [Fintype I] (φ : K →+* Ω)
    (u : I → ℕ → K) (α : K) : Set (MvPolynomial I K) :=
  {P | ∃ (c : I → K) (k : K), Periodic (fun n => ∑ i, c i * u i n) ∧
    HasSum (fun n => φ (∑ i, c i * u i n) * φ α ^ n) (φ k) ∧
    P = (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) - MvPolynomial.C k}

theorem affines_eq (φ : K →+* Ω) (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (ha : PDisc φ α) (y : I → Ω) (v : PValues φ (series a) α y) :
    generators (series a) α = place_affines φ (fun i => (a i).seq) α := by
  have conv (c : I → K) : Summable (fun n => ‖pterm φ (∑ i, c i • series a i) (φ α) n‖) :=
    combination_converges φ (fun i => weight_converges φ (a i) _ ha.2) c
  have E (c : I → K) : pterm φ (∑ i, c i • series a i) (φ α) =
      fun n => φ (∑ i, c i * (a i).seq n) * φ α ^ n := by
    rw [← series_combination]
    funext n; simp [pterm]
  ext P
  constructor
  · rintro ⟨c,z,⟨N,Q,r,nz,eq⟩,rfl⟩
    refine ⟨c,z,(class_zero a hs hm hb c).mp ?_,?_,rfl⟩
    · simp only [← map_smul,← map_sum]
      exact (Submodule.Quotient.mk_eq_zero rational).mpr ⟨N,Q,r⟩
    have H := I4Descenso.Specialization.linearSum φ v c
    rw [← E,← regularSum_place ⟨N,Q,r,nz,eq⟩ H]
    exact H
  rintro ⟨c,z,p,s,h⟩
  have R := periodic_rational p
  rw [series_combination] at R
  rw [← E] at s
  obtain ⟨k,hk⟩ := I4Descenso.Specialization.regularAt φ R s (conv c)
  have Z := φ.injective (regularSum_place hk s)
  subst k
  exact ⟨c,z,hk,h⟩

/-- Theorem B over `φ : K →+* Ω`, with moduli and degrees depending on the weight. -/
theorem theorem_B_at (T : IntegralIndependentAt Ω) (φ : K →+* Ω) (hs : Bases S) {M b D : I → ℕ}
    (a : ∀ i, Weight S (M i) (b i) (D i)) (ha : PDisc φ α) :
    let _ := φ.toAlgebra
    ∃ y : I → Ω, (∀ i, I4Contacto.Absolute φ (φ α) (PowerSeries.mk (a i).seq) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Module.finrank K
          (Submodule.span K (Set.range fun i => periods.mkQ (a i).seq)) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] Ω).toRingHom =
        Ideal.span (place_affines φ (fun i => (a i).seq) α) := by
  let _ : Algebra K Ω := φ.toAlgebra
  obtain ⟨L,c,E,v,pl,pc,h⟩ := common_masks a
  have same : (fun i => (v i).seq) = fun i => (a i).seq := funext h
  let y := fun i => I4Descenso.Specialization.value φ (series v i) (φ α)
  have conv (i : I) := weight_converges φ (v i) _ ha.2
  have vy : PValues φ (series v) α y := fun i => (conv i).of_norm.hasSum
  obtain ⟨r,k⟩ := rank_ideal T φ v hs pl pc ha y vy
  rw [class_rank v hs pl pc] at r
  rw [affines_eq φ v hs pl pc ha y vy,same] at k
  refine ⟨y,fun i => ?_,r.trans ?_,k⟩
  · rw [← h i]
    exact ⟨vy i,conv i⟩
  · have R : (fun i => periods.mkQ (v i).seq) = fun i => periods.mkQ (a i).seq :=
      funext fun i => congrArg _ (h i)
    exact congrArg (fun u : I → (ℕ → K) ⧸ periods =>
      (Module.finrank K (Submodule.span K (Set.range u)) : Cardinal)) R

end General

/-! ### The complex numbers -/

/-- `IntegralIndependentAt` for `Ω = ℂ`, for every `φ : K →+* ℂ`. The coefficients of integral
weights are integers and `φ α` belongs to `K`; the stable theorem applies at that point. A dependence
over `φ` gives one with rational integer coefficients, hence one over the inclusion of `K`. -/
theorem integralIndependentAt_complex : IntegralIndependentAt ℂ := by
  intro S M b D e I _ α φ a hs many hm hb norm ind int ha x vx
  have alg : IsAlgebraic ℚ (φ α) := by
    have h : IsIntegral ℚ α := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α).isIntegral
    exact (h.map φ.toRatAlgHom).isAlgebraic
  obtain ⟨β,hβ⟩ : ∃ β : K, embed β = φ α := ⟨⟨φ α,mem_algebraicClosure_iff.mpr alg⟩,rfl⟩
  have hd : InDisc β := by
    refine ⟨?_,hβ ▸ ha.2⟩
    rintro rfl
    rw [map_zero] at hβ
    exact ha.1 (φ.injective (hβ.symm.trans (map_zero φ).symm))
  have vals : Values (series a) β x := by
    intro i
    have e : term (series a i) (embed β) = pterm φ (series a i) (φ α) := by
      funext n
      obtain ⟨t,ht⟩ := int i n
      simp only [term,pterm,series,PowerSeries.coeff_mk,ht,map_natCast,hβ]
    rw [e]
    exact vx i
  have ai := integral_independent a hs many hm hb norm ind int hd x vals
  by_contra dep
  obtain ⟨P,ne,rel⟩ := integer_relation φ x dep
  have rel' : aeval x (map (Int.castRingHom K) P) = 0 := by
    rw [eval₂_map,Subsingleton.elim (φ.comp (Int.castRingHom K))
      (embed.comp (Int.castRingHom K)),← eval₂_map] at rel
    exact rel
  have z := algebraicIndependent_iff.mp ai _ rel'
  exact ne (MvPolynomial.map_injective _ (Int.cast_injective (α := K)) (z.trans (map_zero _).symm))

/-! ### Corollary 15.4 -/

/-- The statement of `corollary_15_4` from `T`, the independence of integral weights at the finite
places of `E`. At an infinite place `T` is not used. -/
theorem valfinite_of_integral {S : Alphabet} {I : Type} [Fintype I] (hS : Bases S) (M b D : I → ℕ)
    (a : ∀ i, Weight S (M i) (b i) (D i)) (α : K) (nz : α ≠ 0)
    (E : Type) [Field E] [NumberField E] (v : Place E)
    (T : ∀ w : FinitePlace E, IntegralIndependentAt (evaluationField (.inr w : Place E)))
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v,
      (∀ i, I4Contacto.Absolute φ (φ α) (PowerSeries.mk (a i).seq) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (Module.finrank K
        (Submodule.span K (Set.range fun i => periods.mkQ (a i).seq)) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {P | ∃ (c : I → K) (k : K), Periodic (fun n => ∑ i, c i * (a i).seq n) ∧
          HasSum (fun n => φ (∑ i, c i * (a i).seq n) * φ α ^ n) (φ k) ∧
          P = (∑ i, C (c i) * X i) - C k} := by
  have T' : IntegralIndependentAt (evaluationField v) := by
    rcases v with w | w
    · exact integralIndependentAt_complex
    · exact T w
  exact theorem_B_at T' φ hS a ⟨nz,lt⟩

/-- **Corollary 15.4** (Valuation weights at a finite place; label `valfinite`). The weight `a_i` has modulus `M i`,
exponent modulus `b i` and polynomials of degree at most `D i`; `S` is a finite set of pairwise
coprime integers `≥ 2`, as in Corollary `coprimebases` (primes, as in Theorem B: `prime_bases`).
Difference: the place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: `v` may also be an infinite place, with any `φ : K →+* ℂ`.
Difference: absolute convergence of the series at `φ α` is part of the statement. -/
theorem corollary_15_4 {S : Alphabet} {I : Type} [Fintype I] (hS : Bases S) (M b D : I → ℕ)
    (a : ∀ i, Weight S (M i) (b i) (D i)) (α : K) (nz : α ≠ 0)
    (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v,
      (∀ i, I4Contacto.Absolute φ (φ α) (PowerSeries.mk (a i).seq) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (Module.finrank K
        (Submodule.span K (Set.range fun i => periods.mkQ (a i).seq)) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {P | ∃ (c : I → K) (k : K), Periodic (fun n => ∑ i, c i * (a i).seq n) ∧
          HasSum (fun n => φ (∑ i, c i * (a i).seq n) * φ α ^ n) (φ k) ∧
          P = (∑ i, C (c i) * X i) - C k} := by
  exact valfinite_of_integral hS M b D a α nz E v (fun w => integralIndependentAt_finite w) φ lt

end CandidateI.ValuePlace
