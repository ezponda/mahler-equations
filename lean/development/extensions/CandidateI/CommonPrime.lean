import CandidateI.FacePrinted
import CandidateI.Thin.FinalThin
import ArticleOne.I4ContactoLocalAtPlace
import ArticleOne.I4ContactoWindows

/-!
# Article I, Section 8, paragraph "One common prime" (label `commonprime`)

Printed claim: if every supported dilation `s` satisfies (ii) of Theorem `face` for one and the
same `p`, `ν_p(s) log p ≥ c log s − C` with `c > 0`, then the conclusions of Theorem `localbound`
hold with the linear bound `|R(y)|_v ≥ exp(−C₁ h)` at every contracting place (integer `R` of
degree at most `u` outside the ideal, `h = log(2 + ‖R‖)` large), without Lemma `ev` and without
the phase construction; and for coefficients in a fixed number field `E₀`,
`log⁺ |R(y)|_v⁻¹ ≪ 1 + h_aff(R)`.

Route (alternative to the printed one in the scale only):
* `packing`: the packing supply of `I4Contacto.Effective.windows` with one index and
  `D = P_M = p^(⌊log_p M²⌋ + 1)`, the least power of `p` larger than `M²` (so `P_M ≤ p M²`).
  Every retained dilation `t` (`level M ≤ t M^(|S|+2)`) satisfies `ν_p(t) log p > 2 log M`, so
  `P_M ∣ t`; `NoShort` holds since one multiple of `P_M > M²` of absolute value `≤ M²` is `0`.
  The scale is `level M = ⌈e^M⌉` (successive ratio about `e`) and not `2^M`; the conclusion is
  the printed one.
* `strict_atPlace`: `I4Contacto.Effective.packingLocalDependent` gives `StrictLocalBound` (rank,
  ideal and the linear bound) at a complex embedding, and at a finite place through the power
  embedding (`I4Contacto.finiteStrictLocalBound`).
* `adapted_atPlace`: the bound for polynomials with algebraic integer coefficients
  (`I4Contacto.Effective.packingLocalHouse`, at every place), in the form
  `CandidateI.Thin.Final.AdaptedBound _ _ 1`; with the trivial reduction (`J` the basis sublist
  itself) LM2's `CandidateI.Thin.Final.bound_from_adapted` gives the bound over `E₀` with
  `h_aff` (`CandidateI.Thin.Final.PartB`).
* `commonPrime_printed`: the statement with symbols `B i` and the printed support.

The closure check of the main theorems (no subspace provider, no Matveev library, no module of
Lemma `ev` or of the phases, standard foundations only) is in `trust/CommonPrimeCheck.lean`.
-/

noncomputable section

namespace CandidateI.CommonPrime

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Effective Real Filter Finset NumberField
  MvPolynomial
open scoped Classical

/-! ### The packing supply with one index -/

/-- For `c > 0`, eventually `2 log M < c (M − n log M) − C`. -/
theorem eventually_window {c : ℝ} (pc : 0 < c) (C : ℝ) (n : ℕ) :
    ∀ᶠ M : ℕ in atTop, 2 * log M < c * ((M : ℝ) - n * log M) - C := by
  have hA : 0 < c * n + 2 := by positivity
  set ε := c / (2 * (c * n + 2)) with hε
  have pε : 0 < ε := by positivity
  have real : ∀ᶠ x : ℝ in atTop, 2 * log x < c * (x - n * log x) - C := by
    filter_upwards [isLittleO_log_id_atTop.bound pε, eventually_gt_atTop (2 * C / c),
      eventually_ge_atTop 1] with x h1 h2 h3
    have l0 : 0 ≤ log x := log_nonneg h3
    rw [norm_of_nonneg l0, id, norm_of_nonneg (by linarith)] at h1
    have e1 : (c * n + 2) * log x ≤ c * x / 2 := by
      calc (c * n + 2) * log x ≤ (c * n + 2) * (ε * x) := mul_le_mul_of_nonneg_left h1 hA.le
        _ = c * x / 2 := by rw [hε]; field_simp
    have e2 : 2 * C < c * x := by
      have := (div_lt_iff₀ pc).mp h2
      linarith
    nlinarith
  exact tendsto_natCast_atTop_atTop.eventually real

/-- **The packing supply** (one index, `D = P_M`). -/
theorem packing {I : Type} {S : Alphabet} {f : I → Series} (a : ∀ i, Data S (f i))
    {p : ℕ} (hp : 1 < p) {c C : ℝ} (pc : 0 < c)
    (cond : ∀ t, support a t → c * log t - C ≤ (t.factorization p : ℝ) * log p) (d J : ℕ) :
    PackingSupply a Unit d J := by
  unfold PackingSupply
  filter_upwards [eventually_window pc C (Fintype.card S + 2), eventually_gt_atTop 1] with M hM hM1
  have big : M ^ 2 < p ^ (Nat.log p (M ^ 2) + 1) := Nat.lt_pow_succ_log_self hp _
  refine ⟨fun _ => p ^ (Nat.log p (M ^ 2) + 1), fun _ => pow_pos (by omega) _, ?_, ?_⟩
  · intro t ht lo _
    refine ⟨(), ?_⟩
    obtain ⟨lpos, -, llog, -⟩ := levelBounds M
    have tpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, zero_mul] at lo
        omega
      · exact h
    have Mpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have key : (M : ℝ) - (Fintype.card S + 2 : ℕ) * log M ≤ log t := by
      have h1 : ((level M : ℕ) : ℝ) ≤ (t : ℝ) * (M : ℝ) ^ (Fintype.card S + 2) := by
        exact_mod_cast lo
      have h2 := log_le_log (by exact_mod_cast lpos) h1
      rw [log_mul (by exact_mod_cast tpos.ne') (pow_pos Mpos _).ne', log_pow] at h2
      linarith
    have hν : 2 * log M < (t.factorization p : ℝ) * log p := by
      have := cond t ht
      have := mul_le_mul_of_nonneg_left key pc.le
      linarith
    have hpow : M ^ 2 < p ^ t.factorization p := by
      have pp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have r : log (((M ^ 2 : ℕ) : ℝ)) < log (((p ^ t.factorization p : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
        push_cast
        linarith
      have := (log_lt_log_iff (by positivity) (by positivity)).mp r
      exact_mod_cast this
    have hk : Nat.log p (M ^ 2) + 1 ≤ t.factorization p :=
      Nat.log_lt_of_lt_pow (by positivity) hpow
    exact (pow_dvd_pow p hk).trans (Nat.ordProj_dvd t p)
  · intro v _ hv
    simp only [value, Finset.univ_unique, Finset.sum_singleton] at hv ⊢
    by_contra hne
    have h1 : 1 ≤ |v default| := Int.one_le_abs fun h => hne (by rw [h, zero_mul])
    have h2 : ((p ^ (Nat.log p (M ^ 2) + 1) : ℕ) : ℤ) ≤
        |v default * ((p ^ (Nat.log p (M ^ 2) + 1) : ℕ) : ℤ)| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
    have h3 : ((M ^ 2 : ℕ) : ℤ) < ((p ^ (Nat.log p (M ^ 2) + 1) : ℕ) : ℤ) := by exact_mod_cast big
    linarith

/-! ### The linear bound at every place -/

section Places
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {S : Alphabet}
  {f : I → Series} {α : K}

/-- **Rank, ideal and the linear bound at every contracting place** (`StrictLocalBound`), from
the common-prime condition on the formal support. -/
theorem strict_atPlace (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (a : ∀ i, Data S (f i))
    {p : ℕ} (hp : 1 < p) {c C : ℝ} (pc : 0 < c)
    (cond : ∀ t, support a t → c * log t - C ≤ (t.factorization p : ℝ) * log p)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) : StrictLocalBound φ f α := by
  have pack := packing a hp pc cond
  cases v with
  | inr w =>
    obtain ⟨s, h⟩ := packingLocalDependent hs sol (finitePowerEmbedding w φ) nz
      (finitePowerContracting w φ lt) a pack
    obtain ⟨L, field, contains⟩ := I4Contacto.commonField s
    exact finiteStrictLocalBound w φ (h L contains 0 (Or.inl rfl) (finitePowerExtension w φ L))
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s, h⟩ := packingLocalDependent hs sol φ nz lt a pack
    obtain ⟨L, field, contains⟩ := I4Contacto.commonField s
    exact h L contains 1 (Or.inr rfl) (Extension.complex φ L)

end Places

/-! ### Algebraic coefficients -/

section Algebraic
open CandidateI.Thin.Final

/-- The evaluation at the power embedding of a finite place, transported back. -/
theorem finitePowerEval_K {E : Type} [Field E] [NumberField E] {J : Type} [Fintype J] (v : FinitePlace E)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) (α : K) (g : J → Series)
    (P : MvPolynomial J K) :
    WithAbs.equiv (finitePowerAbs v)
        (eval₂Hom (finitePowerEmbedding v φ) (values51 (finitePowerEmbedding v φ) α g) P) =
      eval₂Hom φ (values51 φ α g) P := by
  let e := WithAbs.equiv (finitePowerAbs v)
  change e.toRingHom (eval₂Hom (finitePowerEmbedding v φ) (values51 (finitePowerEmbedding v φ) α g) P) = _
  have he : e.toRingHom.comp (finitePowerEmbedding v φ) = φ := by
    ext x
    exact e.apply_symm_apply (φ x)
  have wf : (fun i => e.toRingHom (values51 (finitePowerEmbedding v φ) α g i)) =
      values51 φ α g := funext (finitePowerValues v φ α g)
  rw [MvPolynomial.map_eval₂Hom, he, wf]

/-- One field: the house bound for `E` gives the bound for `R₀ ∈ 𝓞_E[J]` in terms of `ℓ(R₀)`. -/
theorem house_step {F : Type} [NormedField F] (φ : K →+* F) {J : Type} [Fintype J] (ξ : J → F)
    (E : IntermediateField ℚ K) [NumberField E] {C h₀ : ℝ} (pC : 0 < C) {u : ℕ}
    (bd : ∀ (P : MvPolynomial J K) (h : ℝ), P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h →
      IntegralHouse E P (exp h) → exp (-(C * h)) ≤ ‖eval₂Hom φ ξ P‖)
    (R₀ : MvPolynomial J (𝓞 E)) (ne : R₀ ≠ 0) (deg : R₀.totalDegree ≤ u) :
    exp (-(C * (|h₀| + 1) * (1 + ell R₀) ^ (1 : ℝ))) ≤ ‖evalInt φ ξ R₀‖ := by
  let ι : 𝓞 E →+* K := (algebraMap E K).comp (algebraMap (𝓞 E) E)
  have inj : Function.Injective ι :=
    (algebraMap E K).injective.comp RingOfIntegers.coe_injective
  let P : MvPolynomial J K := MvPolynomial.map ι R₀
  have Pne : P ≠ 0 := fun z => ne (MvPolynomial.map_injective _ inj (z.trans (map_zero _).symm))
  have Pdeg : P.totalDegree ≤ u := by
    have e1 : P.totalDegree = R₀.totalDegree := by
      unfold totalDegree
      rw [support_map_of_injective _ inj]
    rw [e1]
    exact deg
  have l0 := ell_nonneg R₀
  have house : IntegralHouse E P (exp (max h₀ (ell R₀))) := by
    intro j
    refine ⟨(R₀.coeff j : E), ?_, RingOfIntegers.isIntegral_coe _, fun σ => ?_⟩
    · simp only [P, MvPolynomial.coeff_map]
      rfl
    · refine (norm_embedding_le_house _ σ.toRingHom).trans ((house_le_ell R₀ j).trans ?_)
      exact exp_le_exp.mpr (le_max_right _ _)
  have z := bd P _ Pne Pdeg (le_max_left _ _) house
  have ev : evalInt φ ξ R₀ = eval₂Hom φ ξ P := by
    simp only [P, evalInt, eval₂Hom_map_hom]
    rfl
  rw [ev, Real.rpow_one]
  refine le_trans (exp_le_exp.mpr ?_) z
  have m1 : max h₀ (ell R₀) ≤ |h₀| + ell R₀ :=
    max_le (by linarith [le_abs_self h₀]) (by linarith [abs_nonneg h₀])
  have m2 : |h₀| + ell R₀ ≤ (|h₀| + 1) * (1 + ell R₀) := by
    nlinarith [abs_nonneg h₀]
  have m3 : C * max h₀ (ell R₀) ≤ C * (|h₀| + 1) * (1 + ell R₀) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (m1.trans m2) pC.le
  linarith

/-- From the house form of the bound (for every field containing a finite set of constants) to
`AdaptedBound _ _ 1`. -/
theorem adapted_of_house {F : Type} [NormedField F] (φ : K →+* F) {J : Type} [Fintype J]
    (ξ : J → F) (s : Constants)
    (h : ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L → ∀ u : ℕ,
      ∃ C h₀ : ℝ, 0 < C ∧ ∀ (P : MvPolynomial J K) (h : ℝ),
        P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
        exp (-(C * h)) ≤ ‖eval₂Hom φ ξ P‖) :
    AdaptedBound φ ξ 1 := by
  intro u _ E₀ _
  obtain ⟨L, field, contains⟩ := I4Contacto.commonField s
  have : FiniteDimensional ℚ (E₀ ⊔ L : IntermediateField ℚ K) :=
    IntermediateField.finiteDimensional_sup E₀ L
  have nf : NumberField (E₀ ⊔ L : IntermediateField ℚ K) := ⟨⟩
  have sub : (s : Set K) ⊆ (E₀ ⊔ L : IntermediateField ℚ K) :=
    fun x hx => (le_sup_right : L ≤ E₀ ⊔ L) (contains hx)
  obtain ⟨C, h₀, pC, bd⟩ := h (E₀ ⊔ L) sub u
  exact ⟨E₀ ⊔ L, nf, le_sup_left, C * (|h₀| + 1), by positivity,
    fun R₀ ne deg => house_step φ ξ (E₀ ⊔ L) pC bd R₀ ne deg⟩

variable {E₁ : Type} [Field E₁] [NumberField E₁]

/-- **The bound for polynomials with algebraic integer coefficients at every place**, for a list
whose classes are independent, from a packing supply. -/
theorem adapted_atPlace {J ι : Type} [Fintype J] [Fintype ι] {S : Alphabet} {g : J → Series}
    {α : K} (hs : PrimeSet S) (sol : ∀ j, SolutionOn S (g j)) (li : LinearIndependent K (cl ∘ g))
    (a : ∀ j, Data S (g j)) (pack : ∀ d J', PackingSupply a ι d J')
    (v : I4Descenso.Place E₁) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) : AdaptedBound φ (values51 φ α g) 1 := by
  cases v with
  | inr w =>
    obtain ⟨s, h⟩ := packingLocalHouse hs sol li (finitePowerEmbedding w φ) nz
      (finitePowerContracting w φ lt) a pack
    refine adapted_of_house φ _ s fun L _ sub u => ?_
    obtain ⟨C, h₀, pC, bd⟩ := h L sub 0 (Or.inl rfl) (finitePowerExtension w φ L) u
    let N : ℝ := Module.finrank ℚ E₁
    have pN : 0 < N := finitePowerPos
    refine ⟨N * C, h₀, mul_pos pN pC, fun P hh ne deg above house => ?_⟩
    have b := finitePowerExpBound w _ _ (bd P hh ne deg above house)
    rw [finitePowerEval_K w φ α g P] at b
    rw [show -(N * C * hh) = -N * (C * hh) by ring]
    exact b
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s, h⟩ := packingLocalHouse hs sol li φ nz lt a pack
    exact adapted_of_house φ _ s fun L _ sub u => h L sub 1 (Or.inr rfl) (Extension.complex φ L) u

/-- **The bound over a fixed number field `E₀` with `h_aff`**: for every `u ≥ 1` and every
number field `E₀ ⊂ K` there is `M` with `R(y) ≠ 0` and `log⁺ |R(y)|_v⁻¹ ≤ M (1 + h_aff(R))` for
every `R ∈ E₀[Y]` of degree at most `u` outside the ideal. -/
theorem haff_atPlace {I : Type} [Fintype I] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (a : ∀ i, Data S (f i))
    {p : ℕ} (hp : 1 < p) {c C : ℝ} (pc : 0 < c)
    (cond : ∀ t, support a t → c * log t - C ≤ (t.factorization p : ℝ) * log p)
    (v : I4Descenso.Place E₁) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (u : ℕ) (hu : 1 ≤ u) (E₀ : IntermediateField ℚ K) [NumberField E₀] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
      MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (generators f α) →
      evalAt φ (values51 φ α f) R ≠ 0 ∧
        Real.posLog ‖evalAt φ (values51 φ α f) R‖⁻¹ ≤ M * (1 + haff R) := by
  have pack := packing a hp pc cond
  obtain ⟨B₀, ⟨A⟩⟩ := chooseAffineBasis hs sol φ lt
  let g : ↥B₀ → Series := fun j => f j.val
  have li : LinearIndependent K (cl ∘ g) := A.independent
  have hb := adapted_atPlace hs (fun j : ↥B₀ => sol j.val) li (fun j => a j.val)
    (fun d J => (pack d J).restrict a Subtype.val) v φ nz lt
  let D : Reduction φ f α (values51 φ α f) ↥B₀ (values51 φ α g) :=
    { B₀ := B₀
      basis := A
      T := fun j b => if j = b then 1 else 0
      T' := fun b j => if b = j then 1 else 0
      inv := fun b b' => by simp
      value := fun i => ⟨hasValues51 hs sol φ lt i,
        I4Descenso.Specialization.converges φ (sol i) (φ α) lt⟩
      link := fun b => by
        simp only [apply_ite φ, map_one, map_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl }
  obtain ⟨M, hM, h⟩ := bound_from_adapted D (s := 1) le_rfl hb u hu E₀
  refine ⟨M, hM, fun R du out => ?_⟩
  have := h R du out
  rwa [Real.rpow_one] at this

end Algebraic

/-! ### The printed statement -/

section Printed
open CandidateI.FacePrinted CandidateI.Thin.Final

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series}

/-- **Article I, Section 8, "One common prime", printed hypothesis.** The series of the list are
`f i = F_{B i}` for symbols `B i` with entries regular at the origin; every dilation `s` of the
printed support satisfies (ii) of Theorem `face` for one fixed `p`: `c log s − C ≤ ν_p(s) log p`
with `c > 0` (the text takes `p ∈ S`; here `p > 1` suffices). Then at every place `v` of a number
field `E` with an embedding `φ` of `K` into the completion and `0 < |α|_v < 1`:
* the series converge absolutely at `φ α` with sums `y_i = values51 φ α f i`;
* `StrictLocalBound`: the rank and the ideal (`RankAndIdeal`), and for every degree `u` there are
  `C₁, h₀` with `|R(y)|_v ≥ exp(−C₁ h)` for every integer polynomial `R` of degree at most `u`
  outside the ideal with `h = log(2 + ‖R‖_∞) ≥ h₀`;
* assertion (a) of Theorem `thin` in the symbol form (`PartA`: class rank of the symbols, ideal of
  the symbol-level affine forms);
* the bound over a fixed number field `E₀` (`PartB`): `log⁺ |R(y)|_v⁻¹ ≤ M (1 + h_aff(R))` for
  `R ∈ E₀[Y]` of degree at most `u` outside the ideal, with `R(y) ≠ 0`.
The proof uses neither Lemma `ev` nor the phase construction; the scales are `⌈e^M⌉` instead of
`2^M` (see the module header). -/
theorem commonPrime_printed {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    {p : ℕ} (hp : 1 < p) {c C : ℝ} (pc : 0 < c)
    (cond : ∀ s, PrintedSupport B s → c * log s - C ≤ (s.factorization p : ℝ) * log p) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ StrictLocalBound φ f α ∧
      PartA φ B α (values51 φ α f) ∧ PartB φ B α (values51 φ α f) := by
  have sol := solutions_of_symbols hs B reg sym
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  let a : ∀ i, Effective.Data S (f i) := fun i => data hs (B i) D (N i) one (hDN i) (sym i)
  have cond' : ∀ t, support a t → c * log t - C ≤ (t.factorization p : ℝ) * log p :=
    fun t ht => cond t ht
  have strict := strict_atPlace hs sol a hp pc cond' v φ nz lt
  have ff : f = fun i => I4Base.Operators.action hs (B i) := funext sym
  have ideal : idealForms B α = generators f α := by
    rw [ff]
    exact idealForms_eq hs B reg α
  refine ⟨fun i => ⟨hasValues51 hs sol φ lt i,
      I4Descenso.Specialization.converges φ (sol i) (φ α) lt⟩, strict, ?_, ?_⟩
  · obtain ⟨rank, ker⟩ := strict.1
    refine ⟨rank.trans (congrArg (Nat.cast (R := Cardinal)) (classRank_symbols hs B reg sym)), ?_⟩
    rw [ideal]
    exact ker
  · intro u hu E₀ _
    obtain ⟨M, -, h⟩ := haff_atPlace hs sol a hp pc cond' v φ nz lt u hu E₀
    refine ⟨M, fun R du out => h R du ?_⟩
    rw [← ideal]
    exact out

/-- The same with the printed `p ∈ S`. -/
theorem commonPrime_printed_mem {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    {p : ℕ} (hpS : p ∈ S) {c C : ℝ} (pc : 0 < c)
    (cond : ∀ s, PrintedSupport B s → c * log s - C ≤ (s.factorization p : ℝ) * log p) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ StrictLocalBound φ f α ∧
      PartA φ B α (values51 φ α f) ∧ PartB φ B α (values51 φ α f) :=
  commonPrime_printed hs v φ nz lt B reg sym (hs p hpS).one_lt pc cond

end Printed

end CandidateI.CommonPrime
