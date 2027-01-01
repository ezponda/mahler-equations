import CandidateI.RotDiffTwo
import CandidateI.Torsion

/-!
# Corollary `movedpoints` (1) and (4) (Article I, Section `app:moved`)

Setting of the printed corollary: `f = Σ_i c_i θ^{k_i} F_{a_i}` with distinct pairs
`(a_i, k_i)`, `a_i ≥ 1`, coefficients not all zero (rational for (1)), where
`F_a(0) = 0` and `(1 - Σ_{s ∈ S} V_s)^a F_a = z/(1-z)`. Here `S = {p, q, r}` is any
alphabet of two or three primes, `p ≠ q` (printed: `{2,3,5}`).

* `values_rescale`: the value at `α` of `f(ηz) - f(z)` is `f(ηα) - f(α)` (both series
  converge since `|η| = 1`).
* `movedpoints_four` (part (4)): at every contracting place, `f(α)` and `f(-α)` are not
  both algebraic over `K` (`p = 2`, `η = -1`).
* `movedpoints_one` (part (1)): a continuous ring endomorphism `σ` of the evaluation
  field with `σ(β) = ξβ`, `ξ ≠ 1` a root of unity of `p`-power order, `p ∈ S`, forces
  `f(β)` to be transcendental over `ℚ`. The root `ξ` is taken in `K` (printed: in `ℂ_v`;
  every root of unity of `ℂ_v` is the image of one in `K`, since `φ(K)` is algebraically
  closed in `ℂ_v`; that remark is not formalized here).

Part (1) with the root of unity in `ℂ_v` is `CandidateI/MovedPointsRoots.lean`; part (3) is
`CandidateI/MovedPointsComplex.lean`. Part (2) is not formalized (local Galois theory).

Route: `RotDiffTwo.moved_step` (Lemma `rotdiff`, Theorem A(1)), `values_rescale`, rational
coefficients of `F_a` (`coeff_rat`), and `CandidateI.Torsion` (continuity of `σ`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto
open scoped Classical

namespace CandidateI.MovedPoints
noncomputable section

variable {S : Alphabet}

/-- `θ^k F` solves an equation over `S` when `F` does. -/
theorem solution_euler (hs : PrimeSet S) (w : S → K) (a k : ℕ) {F : Series}
    (hz : PowerSeries.constantCoeff F = 0)
    (hF : AllowedRHS (applyOp S ((1 - ∑ s, C (w s) * X s) ^ a) F)) :
    SolutionOn S (euler k F) := by
  have h := RotDiff.euler_allowed k hF
  rw [RotDiff.euler_applyOp hs k _ hz, RotDiff.eulerPolynomial_den] at h
  refine ⟨hs, RotDiff.euler_zero_coeff k hz, _, ?_, h⟩
  intro h0
  have := congrArg MvPolynomial.constantCoeff h0
  simp [map_sum] at this

theorem solution_comb (hs : PrimeSet S) (w : S → K) {ι : Type} [Fintype ι] (a k : ι → ℕ)
    (c : ι → K) (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, AllowedRHS (applyOp S ((1 - ∑ s, C (w s) * X s) ^ a i) (F i))) :
    SolutionOn S (Moved.comb c k F) := by
  apply (familyIff hs _).1
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((familyIff hs _).2 (solution_euler hs w (a i) (k i) (hz i) (hF i)))

theorem norm_root {F : Type*} [NormedField F] {x : F} {N : ℕ} (hN : 0 < N) (h : x ^ N = 1) :
    ‖x‖ = 1 := by
  have : ‖x‖ ^ N = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hN.ne').1 this

/-- The value of `f(ηz) - f(z)` at `α` is `f(ηα) - f(α)`. -/
theorem values_rescale {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) {f : Series}
    (sol : SolutionOn S f) (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    {α η : K} (lt : ‖φ α‖ < 1) (hη : ‖φ η‖ = 1) :
    values51 φ α (fun _ : Unit => PowerSeries.rescale η f - f) () =
      values51 φ (η * α) (fun _ : Unit => f) () - values51 φ α (fun _ : Unit => f) () := by
  have lt' : ‖φ (η * α)‖ < 1 := by rw [map_mul, norm_mul, hη, one_mul]; exact lt
  have h1 := hasValues51 hs (fun _ : Unit => sol) φ lt' ()
  have h2 := hasValues51 hs (fun _ : Unit => sol) φ lt ()
  have h3 := h1.sub h2
  show (∑' n, placeTerm φ (φ α) (PowerSeries.rescale η f - f) n) = _
  refine HasSum.tsum_eq ?_
  convert h3 using 1
  funext n
  simp only [placeTerm, PowerSeries.coeff_rescale, map_sub, map_mul, map_pow, mul_pow]
  ring

/-- Transcendence over `K` (through `φ`) implies transcendence over `ℚ`. -/
theorem transcendental_rat {F : Type*} [Field F] [CharZero F] (φ : K →+* F) {y : F}
    (h : letI := φ.toAlgebra; Transcendental K y) : Transcendental ℚ y := by
  let _ : Algebra K F := φ.toAlgebra
  rintro ⟨P, hP, hy⟩
  apply h
  refine ⟨P.map (algebraMap ℚ K), (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).2 hP,
    ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hy
  rwa [Subsingleton.elim ((algebraMap K F).comp (algebraMap ℚ K)) (algebraMap ℚ F)]

/-! ### Part (4) -/

/-- **Corollary `movedpoints`(4).** For every `α ∈ K^×` and every place with `|α|_v < 1`,
`f(α)` and `f(-α)` are not both algebraic over `K`. Coefficients `c_i ∈ K`. -/
theorem movedpoints_four {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hp2 : p.val = 2) (hpq : p ≠ q) {ι : Type}
    [Fintype ι] (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (c : ι → K) (hc : ∃ i, c i ≠ 0) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    ¬ (IsAlgebraic K (values51 φ α (fun _ : Unit => Moved.comb c k F) ()) ∧
      IsAlgebraic K (values51 φ (-α) (fun _ : Unit => Moved.comb c k F) ())) := by
  let _ : Algebra K (I4Descenso.evaluationField v) := φ.toAlgebra
  have hη : (-1 : K) ^ (p.val ^ 1) = 1 := by rw [hp2]; norm_num
  have hη1 : (-1 : K) ≠ 1 := by norm_num
  have step := RotDiffTwo.moved_step hs p q r hS hpq a k ha hinj F hz hF c hc 1 hη hη1 v φ nz lt
  have hA : ∀ i, AllowedRHS
      (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i)) := by
    intro i
    rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i) =
      RotDiffTwo.geom from hF i]
    exact RotDiff.allowed_geom
  have sol := solution_comb hs (fun _ => 1) a k c F hz hA
  have hn : ‖φ (-1)‖ = 1 := by rw [map_neg, map_one, norm_neg, norm_one]
  rw [values_rescale hs sol v φ lt hn, neg_one_mul] at step
  rintro ⟨h1, h2⟩
  exact step ((h2.isIntegral.sub h1.isIntegral).isAlgebraic)

/-! ### Rational coefficients -/

/-- The coefficients of `F_a` are rational. -/
theorem coeff_rat (hs : PrimeSet S) (a : ℕ) {F : Series} (hz : PowerSeries.constantCoeff F = 0)
    (hF : applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a) F = RotDiffTwo.geom) (n : ℕ) :
    PowerSeries.coeff n F ∈ (Rat.castHom K).range := by
  set P := (1 - ∑ s : S, C (1 : K) * X s) with hP
  have main : ∀ n, ∀ t, t ≤ a →
      PowerSeries.coeff n (applyOp S (P ^ (a - t)) F) ∈ (Rat.castHom K).range := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro t
      induction t with
      | zero =>
        intro _
        rw [Nat.sub_zero, hF, RotDiffTwo.geom, PowerSeries.coeff_mk]
        split_ifs
        · exact Subring.zero_mem _
        · exact Subring.one_mem _
      | succ t iht =>
        intro ht
        have e : a - t = (a - (t + 1)) + 1 := by omega
        have h1 := iht (by omega)
        rw [e, pow_succ', opMul hs _ _ hz, RotDiffTwo.coeff_P] at h1
        by_cases hn : n = 0
        · subst hn
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, opNormalized _ hz]
          exact Subring.zero_mem _
        have hsum : (∑ s : S, if s.val ∣ n then
            PowerSeries.coeff (n / s.val) (applyOp S (P ^ (a - (t + 1))) F) else 0) ∈
            (Rat.castHom K).range := by
          refine Subring.sum_mem _ fun s _ => ?_
          split_ifs
          · exact ihn _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (hs _ s.property).one_lt)
              (t + 1) ht
          · exact Subring.zero_mem _
        have := Subring.add_mem _ h1 hsum
        rwa [sub_add_cancel] at this
  have := main n a le_rfl
  rwa [Nat.sub_self, pow_zero, opOne] at this

theorem coeff_comb {ι : Type} [Fintype ι] (c : ι → K) (k : ι → ℕ) (F : ι → Series) (n : ℕ) :
    PowerSeries.coeff n (Moved.comb c k F) =
      ∑ i, c i * ((n : K) ^ k i * PowerSeries.coeff n (F i)) := by
  rw [Moved.comb, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_smul, coeffEuler, eulerLet, smul_eq_mul]

theorem comb_rat (hs : PrimeSet S) {ι : Type} [Fintype ι] (a k : ι → ℕ) (c : ι → ℚ)
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom) :
    ∃ b : ℕ → ℚ, ∀ n, PowerSeries.coeff n (Moved.comb (fun i => (c i : K)) k F) = (b n : K) := by
  have h : ∀ n, PowerSeries.coeff n (Moved.comb (fun i => (c i : K)) k F) ∈
      (Rat.castHom K).range := by
    intro n
    rw [coeff_comb]
    refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ⟨c i, rfl⟩
      (Subring.mul_mem _ ⟨(n : ℚ) ^ k i, by simp⟩ (coeff_rat hs (a i) (hz i) (hF i) n))
  choose b hb using h
  exact ⟨b, fun n => (hb n).symm⟩

/-! ### Part (1) -/

/-- **Corollary `movedpoints`(1).** Let `σ` be a continuous ring endomorphism of the
evaluation field of a place `v` with `σ(β) = ξβ`, where `|β|_v < 1` and `ξ ≠ 1` is a root of
unity of order dividing `p^e`, `p ∈ S`. Then `f(β)` is transcendental over `ℚ`. -/
theorem movedpoints_one {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (c : ι → ℚ) (hc : ∃ i, c i ≠ 0) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v)
    (σ : I4Descenso.evaluationField v →+* I4Descenso.evaluationField v) (hσ : Continuous σ)
    {β ξ : K} (nz : β ≠ 0) (lt : ‖φ β‖ < 1) (e : ℕ) (hξ : ξ ^ (p.val ^ e) = 1) (hξ1 : ξ ≠ 1)
    (hσβ : σ (φ β) = φ ξ * φ β) :
    letI : CharZero (I4Descenso.evaluationField v) := charZero_of_injective_ringHom φ.injective
    Transcendental ℚ (values51 φ β (fun _ : Unit => Moved.comb (fun i => (c i : K)) k F) ()) := by
  let _ : CharZero (I4Descenso.evaluationField v) := charZero_of_injective_ringHom φ.injective
  have hc' : ∃ i, (c i : K) ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, by exact_mod_cast hi⟩
  have step := RotDiffTwo.moved_step hs p q r hS hpq a k ha hinj F hz hF _ hc' e hξ hξ1 v φ nz lt
  have hA : ∀ i, AllowedRHS
      (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i)) := by
    intro i
    rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i) =
      RotDiffTwo.geom from hF i]
    exact RotDiff.allowed_geom
  have sol := solution_comb hs (fun _ => 1) a k (fun i => (c i : K)) F hz hA
  have hn : ‖φ ξ‖ = 1 :=
    norm_root (pow_pos (hs _ p.property).pos e) (by rw [← map_pow, hξ, map_one])
  rw [values_rescale hs sol v φ lt hn] at step
  have hd := transcendental_rat φ step
  obtain ⟨b, hb⟩ := comb_rat hs a k c F hz hF
  have lt' : ‖φ (ξ * β)‖ < 1 := by rw [map_mul, norm_mul, hn, one_mul]; exact lt
  have term (z : K) (n : ℕ) : placeTerm φ (φ z) (Moved.comb (fun i => (c i : K)) k F) n =
      (b n : I4Descenso.evaluationField v) * φ z ^ n := by
    rw [placeTerm, hb n, map_ratCast]
  have h := hasValues51 hs (fun _ : Unit => sol) φ lt ()
  have h' := hasValues51 hs (fun _ : Unit => sol) φ lt' ()
  have e1 : placeTerm φ (φ β) (Moved.comb (fun i => (c i : K)) k F) =
      fun n => (b n : I4Descenso.evaluationField v) * φ β ^ n := funext (term β)
  have e2 : placeTerm φ (φ (ξ * β)) (Moved.comb (fun i => (c i : K)) k F) =
      fun n => (b n : I4Descenso.evaluationField v) * (φ ξ * φ β) ^ n := by
    funext n
    rw [term, map_mul]
  rw [e1] at h
  rw [e2] at h'
  exact Torsion.transcendental_value σ hσ b hσβ h h' hd

end

end CandidateI.MovedPoints
