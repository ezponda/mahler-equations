import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMain
import ArticleOne.I4DescensoPrintedRotClasses
import CandidateI.Orbits.NormProduct
import CandidateI.PrincipalNotation

/-!
# Corollary 13.3 of Article I (Bound at a point satisfying (PS))

Printed statement (label `markedbound`): assume (PS) and fix an operator list as in Theorem 2.1 with value tuple
`y` in the given complex embedding. Fix an integer `u ≥ 1`. For every `R ∈ ℤ[Y]` of degree at most `u` outside
the specialized affine ideal, put `h = log(2 + ‖R‖_∞)`. For all sufficiently large `h`,
`|R(y)| ≥ exp(-h^C)`, with `C` depending on the point, the list and `u`.

* `exists_rotated`: at each contracting embedding a list of operator series whose values are `y` or `ȳ`.
* `exists_affine`: these values as affine forms in the values of the auxiliary list.
* `exists_measure`: the bound of Theorem 10.1 for the auxiliary list, with the empty list included.
* `bound_of_values`: the bound for a list of operator series; `markedbound`: the printed statement.

The integer polynomial of the proof is `NormProduct.exists_product`.
-/

set_option autoImplicit false
open ArticleI NumberField MvPolynomial Finset Filter
open I4Descenso I4Descenso.Specialization
open scoped Classical ComplexConjugate

namespace CandidateI.Orbits.MarkedBound
noncomputable section
open NormProduct

variable {K₀ : Type} [Field K₀] [NumberField K₀]

/-- **Rotated lists.** At an embedding `σ` with `|σ(α)| < 1` there are operator series `G_i` whose values at
`σ(α)` are the values `y_i` of the given list in the embedding `ι`, or their complex conjugates. -/
theorem exists_rotated (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ) (ι σ : ArticleI.K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e) (contract : ‖σ (j α)‖ < 1) {I : Type} (f : I → Series)
    (mem : ∀ i, f i ∈ operatorSeries) :
    ∃ G : I → Series, (∀ i, G i ∈ operatorSeries) ∧
      ((∀ i, value σ (G i) (σ (j α)) = value ι (f i) (ι (j α))) ∨
        ∀ i, value σ (G i) (σ (j α)) = conj (value ι (f i) (ι (j α)))) := by
  obtain ⟨ζ, root, image⟩ := mark.image (σ.comp j) contract
  obtain ⟨a, power, val⟩ := Rotation.liftRotation σ mark.exponent_pos root
  have invRoot : a⁻¹ ^ e = 1 := by rw [inv_pow, power, inv_one]
  have an : a ≠ 0 := PrintedRotation.rootNotZero mark.exponent_pos power
  have moved (φ : ArticleI.K →+* ℂ) (w : ℂ) (hw : σ (j α) = σ a * w) (i : I) :
      value σ (PowerSeries.rescale a⁻¹ (PowerSeries.map (Rotation.relabel σ φ).toRingHom (f i))) (σ (j α)) =
        Rotation.evalSeries φ (f i) w := by
    change Rotation.evalSeries σ _ _ = _
    have scaled : σ a⁻¹ * σ (j α) = w := by
      rw [hw, map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero σ).mpr an), one_mul]
    rw [Rotation.evalSeries_rescale, scaled, Rotation.evalSeries_map, Rotation.relabel_comp]
  have stable (φ : ArticleI.K →+* ℂ) (i : I) :
      PowerSeries.rescale a⁻¹ (PowerSeries.map (Rotation.relabel σ φ).toRingHom (f i)) ∈ operatorSeries :=
    PrintedRotation.operatorStability (mapOperatorSeries _ (mem i)) mark.exponent_pos invRoot
  rcases image with direct | conjugate
  · refine ⟨_, stable ι, Or.inl (moved ι (ι (j α)) ?_)⟩
    rw [val]
    exact direct
  · refine ⟨_, stable ((starRingEnd ℂ).comp ι), Or.inr fun i => ?_⟩
    rw [moved ((starRingEnd ℂ).comp ι) (conj (ι (j α))) (by rw [val]; exact conjugate)]
    exact (Rotation.evalSeries_conj ι (f i) (ι (j α))).symm

/-- A series in the span of the auxiliary classes has at `σ(β)` the value of an affine form with coefficients in
`K` in the auxiliary values. -/
theorem exists_affine {J : Type} [Fintype J] {G : Series} {g : J → Series} (Gmem : G ∈ operatorSeries)
    (gmem : ∀ j, g j ∈ operatorSeries)
    (inside : cl G ∈ Submodule.span ArticleI.K (Set.range fun j => cl (g j)))
    (σ : ArticleI.K →+* ℂ) {β : ArticleI.K} (lt : ‖σ β‖ < 1) :
    ∃ (k : ArticleI.K) (c : J → ArticleI.K),
      value σ G (σ β) = σ k + ∑ j, σ (c j) * value σ (g j) (σ β) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ArticleI.K).mp inside
  have Gval : HasSum (term σ G (σ β)) (value σ G (σ β)) := (operatorConverges σ Gmem _ lt).of_norm.hasSum
  have gval (j : J) : HasSum (term σ (g j) (σ β)) (value σ (g j) (σ β)) :=
    (operatorConverges σ (gmem j) _ lt).of_norm.hasSum
  let r := G - ∑ j, c j • g j
  have hr : r ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl r = 0
    rw [show r = G - ∑ j, c j • g j from rfl, map_sub, map_sum, sub_eq_zero]
    simpa only [map_smul] using hc.symm
  have rmem : r ∈ operatorSpace :=
    operatorSpace.sub_mem Gmem (operatorSpace.sum_mem fun j _ => operatorSpace.smul_mem (c j) (gmem j))
  have conv := operatorConverges σ (show r ∈ operatorSeries from rmem) (σ β) lt
  have eq (n : ℕ) : term σ r (σ β) n = term σ G (σ β) n - term σ (∑ j, c j • g j) (σ β) n := by
    change σ (PowerSeries.coeff n (G - ∑ j, c j • g j)) * σ β ^ n =
      σ (PowerSeries.coeff n G) * σ β ^ n - σ (PowerSeries.coeff n (∑ j, c j • g j)) * σ β ^ n
    rw [map_sub, map_sub, sub_mul]
  have vals : HasSum (term σ r (σ β)) (value σ G (σ β) - ∑ j, σ (c j) * value σ (g j) (σ β)) :=
    (funext eq).symm ▸ Gval.sub (linearSum σ gval c)
  obtain ⟨k, hk⟩ := rationalValue σ hr conv
  exact ⟨k, c, sub_eq_iff_eq_add.mp (vals.tsum_eq.symm.trans hk)⟩

/-- Theorem 10.1 for the auxiliary list when no finite place contracts `α`: at some contracting complex embedding
the value of an integer polynomial `P` of degree at most `D` is at least `exp(-H^E)`, `log ‖P‖ ≤ H`.
Uses: input (a). -/
theorem exists_measure [ExternalInput.Evertse] {I : Type} {F : I → Series} (A : AuxiliaryModel F) {α : K₀} (ne : α ≠ 0)
    (noFinite : ∀ v : FinitePlace K₀, 1 ≤ v α) (v₀ : InfinitePlace K₀) (lt₀ : v₀ α < 1) (D : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∃ H₁ : ℝ, ∀ H, H₁ ≤ H → ∀ P : MvPolynomial A.J ℤ, P ≠ 0 → P.totalDegree ≤ D →
      heightZ P ≤ H → ∃ v : InfinitePlace K₀, v α < 1 ∧
        Real.exp (-(H ^ E)) ≤ ‖aeval (fun i => valueAt (v.embedding α) (Mesh.input A.data.columns i)) P‖ := by
  rcases isEmpty_or_nonempty A.J with empty | nonempty
  · refine ⟨1, le_rfl, 0, fun H hH P hP _ _ => ⟨v₀, lt₀, ?_⟩⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, P = C n := ⟨_, eq_C_of_isEmpty P⟩
    have n0 : n ≠ 0 := fun h => hP (by rw [h, map_zero])
    rw [aeval_C, algebraMap_int_eq, eq_intCast, Complex.norm_intCast, Real.rpow_one]
    have one : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans one
  · obtain ⟨ρ, δ, m, η, par, ev⟩ := rationalShortMeasure A.prime A.many (D + 1) D.succ_pos A.data A.rational
      ne v₀ lt₀
    obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp ev
    have ηp : 0 < η := par.bounds.1
    have ρp : 0 < ρ := par.positive
    refine ⟨Bands.exponent η ρ (D + 1), ?_, H₁, fun H hH P hP deg height => ?_⟩
    · have : 0 ≤ 2 * (1 + ρ) / η * (4 / η) ^ (D + 1 - 1) := by positivity
      unfold Bands.exponent
      linarith
    · obtain ⟨v, lt, big⟩ := hH₁ H hH P hP (deg.trans D.le_succ) height
      rcases v with v | v
      · refine ⟨v, lt, big.le.trans_eq ?_⟩
        have o : observed (Mesh.input A.data.columns) P α (.inl v) =
            ‖aeval (fun i => valueAt (v.embedding α) (Mesh.input A.data.columns i)) (ratPoly P)‖ := rfl
        rw [o, ratPoly, aeval_def, eval₂_map, aeval_def]
        exact congrArg (fun f => ‖eval₂ f _ P‖) (Subsingleton.elim _ _)
      · exact absurd lt (not_lt.mpr (noFinite v))

/-- **Corollary 13.3 for a list of operator series.** `ι` is the given embedding, `mark` is (PS) with the
exponent `e`, and `R(y) ≠ 0` replaces the condition on the affine ideal. The bound holds with `C = C_D + 1`,
where `C_D` is the exponent of Theorem 10.1 for the auxiliary list. Uses: input (a). -/
theorem bound_of_values [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ) (ι : ArticleI.K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e) {I : Type} [Fintype I] (f : I → Series)
    (mem : ∀ i, f i ∈ operatorSeries) (u : ℕ) :
    ∃ C H₀ : ℝ, ∀ R : MvPolynomial I ℤ, R.totalDegree ≤ u →
      aeval (fun i => value ι (f i) (ι (j α))) R ≠ 0 → H₀ ≤ Real.log (2 + sizeZ R) →
        Real.exp (-(Real.log (2 + sizeZ R) ^ C)) ≤ ‖aeval (fun i => value ι (f i) (ι (j α))) R‖ := by
  let V := {v : InfinitePlace K₀ // v α < 1}
  choose σ restr using fun v : InfinitePlace K₀ => extendComplexEmbedding j v.embedding
  have read (v : InfinitePlace K₀) : σ v (j α) = v.embedding α := DFunLike.congr_fun (restr v) α
  have lt (v : V) : ‖σ v.1 (j α)‖ < 1 := by
    rw [read, InfinitePlace.norm_embedding_eq]
    exact v.2
  choose G Gmem Gval using fun v : V => exists_rotated j α e ι (σ v.1) mark (lt v) f mem
  obtain ⟨A⟩ := auxiliarySupply (V × I) (fun p => G p.1 p.2) fun p => Gmem p.1 p.2
  choose k c aff using fun p : V × I =>
    exists_affine (Gmem p.1 p.2) A.solution (A.spans p) (σ p.1.1) (lt p.1)
  let x (v : V) (i : A.J) : ℂ := value (σ v.1) (embeddedInput A.data i) (σ v.1 (j α))
  have xval (v : V) : x v = fun i => valueAt (v.1.embedding α) (Mesh.input A.data.columns i) := by
    funext i
    rw [← read]
    exact evalSeries_embeddedInput A.data (σ v.1) (σ v.1 (j α)) i
  set y : I → ℂ := fun i => value ι (f i) (ι (j α)) with hy
  -- the forms at the place `v` take the values `y` or their conjugates
  have norms (v : V) (R : MvPolynomial I ℤ) :
      ‖aeval (fun i => σ v.1 (k (v, i)) + ∑ i', σ v.1 (c (v, i) i') * x v i') R‖ = ‖aeval y R‖ := by
    have z : (fun i => σ v.1 (k (v, i)) + ∑ i', σ v.1 (c (v, i) i') * x v i') =
        fun i => value (σ v.1) (G v i) (σ v.1 (j α)) := funext fun i => (aff (v, i)).symm
    rw [z]
    rcases Gval v with h | h
    · rw [funext h]
    · rw [funext h, ← map_int_aeval (starRingEnd ℂ) y R]
      exact Complex.norm_conj _
  obtain ⟨D, B, B1, prod⟩ := exists_product (fun v i => k (v, i)) (fun v i => c (v, i)) u
    (fun v : V => σ v.1) x
  obtain ⟨E, E1, H₁, measure⟩ := exists_measure A mark.ne_zero mark.finite (InfinitePlace.mk (ι.comp j))
    mark.inside.2 D
  let M : ℝ := 1 + D * Real.log B + D
  have logB : 0 ≤ Real.log B := Real.log_nonneg B1
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have M1 : 1 ≤ M := by
    have := mul_nonneg D0 logB
    unfold M
    linarith
  refine ⟨E + 1, max (max H₁ 1) (2 * M ^ E), fun R hR ne large => ?_⟩
  set h := Real.log (2 + sizeZ R) with hh
  have h1 : 1 ≤ h := (le_max_right _ _).trans ((le_max_left _ _).trans large)
  have hH : H₁ ≤ h := (le_max_left _ _).trans ((le_max_left _ _).trans large)
  have hM : 2 * M ^ E ≤ h := (le_max_right _ _).trans large
  have h0 : 0 < h := by linarith
  obtain ⟨P, P0, deg, coef, vals⟩ := prod R hR fun v z => ne (by
    rw [← norm_eq_zero, ← norms v R, z, norm_zero])
  -- the height of `P`
  have s0 : (0 : ℝ) ≤ sizeZ R := Nat.cast_nonneg _
  have sizeLe : size R ≤ Real.exp h := by
    rw [hh, Real.exp_log (by linarith)]
    exact max_le (by linarith) (by linarith)
  have S1 := one_le_size R
  have BS : 1 ≤ B * size R := one_le_mul_of_one_le_of_one_le B1 S1
  have logS : Real.log (size R) ≤ h := (Real.log_le_iff_le_exp (by linarith)).mpr sizeLe
  have logBS : Real.log ((B * size R) ^ D) ≤ D * Real.log B + D * h := by
    rw [Real.log_pow, Real.log_mul (by linarith) (by linarith), mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_left logS D0) _
  have Mh : 1 + (D * Real.log B + D * h) ≤ M * h := by
    have h2 : D * Real.log B ≤ D * Real.log B * h := le_mul_of_one_le_right (mul_nonneg D0 logB) h1
    unfold M
    nlinarith
  have power1 : (1 : ℝ) ≤ (B * size R) ^ D := one_le_pow₀ BS
  have height : heightZ P ≤ M * h := by
    refine le_trans ?_ Mh
    have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have b : max 2 (sizeZ P : ℝ) ≤ 2 * (B * size R) ^ D := max_le (by linarith) (by linarith)
    calc heightZ P ≤ Real.log (2 * (B * size R) ^ D) := Real.log_le_log (by positivity) b
      _ = Real.log 2 + Real.log ((B * size R) ^ D) := Real.log_mul two_ne_zero (by linarith)
      _ ≤ _ := add_le_add l2 logBS
  have hMh : h ≤ M * h := le_mul_of_one_le_left h0.le M1
  obtain ⟨v, hv, big⟩ := measure (M * h) (hH.trans hMh) P P0 deg height
  have up := vals ⟨v, hv⟩
  rw [norms ⟨v, hv⟩ R, xval ⟨v, hv⟩] at up
  have lower := big.trans up
  -- comparison of the exponents
  have expBS : (B * size R) ^ D ≤ Real.exp (M * h) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]
    linarith
  have w0 : 0 ≤ ‖aeval y R‖ := norm_nonneg _
  have key : Real.exp (-((M * h) ^ E)) ≤ Real.exp (M * h) * ‖aeval y R‖ :=
    lower.trans (mul_le_mul_of_nonneg_right expBS w0)
  have sum : (M * h) ^ E + M * h ≤ h ^ (E + 1) := by
    have e1 : M * h ≤ (M * h) ^ E := by
      conv_lhs => rw [← Real.rpow_one (M * h)]
      exact Real.rpow_le_rpow_of_exponent_le (h1.trans hMh) E1
    have e2 : (M * h) ^ E = M ^ E * h ^ E := Real.mul_rpow (by linarith) h0.le
    have e3 : h ^ (E + 1) = h * h ^ E := by rw [Real.rpow_add_one h0.ne', mul_comm]
    have e4 : 2 * M ^ E * h ^ E ≤ h * h ^ E := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg h0.le E)
    rw [e3]
    linarith
  calc Real.exp (-(h ^ (E + 1))) ≤ Real.exp (-((M * h) ^ E) - M * h) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-((M * h) ^ E)) * Real.exp (-(M * h)) := by rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ Real.exp (M * h) * ‖aeval y R‖ * Real.exp (-(M * h)) :=
        mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ = ‖aeval y R‖ := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Corollary 13.3** (Bound at a point satisfying (PS); label `markedbound`). Assume (PS) at `a` (`printedMark`)
and let `y` be the values of the series `F_{B_i}` at `a` in the given complex embedding. For every `u` there are
`C` and `H₀` such that every `R ∈ ℤ[Y]` of degree at most `u` outside the specialized affine ideal satisfies
`|R(y)| ≥ exp(-h^C)` when `h = log(2 + ‖R‖_∞) ≥ H₀`. `sizeZ R` is `‖R‖_∞` and `idealForms B a` is the set of
affine forms of Theorem 2.1 evaluated at `a`.
Uses: input (a), through Theorem 10.1 and Theorem 2.1(b).
Difference: `u = 0` is allowed. The printed remark that the threshold is ineffective is not a formal claim. -/
theorem markedbound [ExternalInput.Evertse] {S : Alphabet} {L : Labels} {I : Type} [Fintype I] (hS : PrimeSet S)
    (B : I → L → RowRing S) (reg : ∀ i j, Manuscript.RegularOperator S (B i j)) {a : ArticleI.K} {e : ℕ}
    (mark : I4Base.printedMark a e) :
    ∃ y : I → ℂ, (∀ i, I4Contacto.Absolute embed (embed a) (I4Base.Operators.action hS (B i)) (y i)) ∧
      ∀ u : ℕ, ∃ C H₀ : ℝ, ∀ R : MvPolynomial I ℤ, R.totalDegree ≤ u →
        MvPolynomial.map (Int.castRingHom ArticleI.K) R ∉ Ideal.span (Thin.Final.idealForms B a) →
        H₀ ≤ Real.log (2 + sizeZ R) →
          Real.exp (-(Real.log (2 + sizeZ R) ^ C)) ≤ ‖aeval y R‖ := by
  have point := (I4Base.markedPoint_iff a e).mpr mark
  obtain ⟨y, abs, _, ideal⟩ := PrincipalNotation.complexForm hS B reg mark.1.2
    (I4Base.markedAtPoint a e mark S I _ (I4Base.Operators.solutions hS B reg))
  refine ⟨y, abs, fun u => ?_⟩
  have mem (i : I) : I4Base.Operators.action hS (B i) ∈ operatorSeries :=
    ⟨S, I4Base.Operators.solutions hS B reg i⟩
  obtain ⟨C, H₀, h⟩ := bound_of_values (pointInclusion a) (pointGenerator a) e embed point _ mem u
  have same : (fun i => value embed (I4Base.Operators.action hS (B i)) (embed (pointInclusion a (pointGenerator a)))) =
      y := funext fun i => (abs i).1.tsum_eq
  rw [same] at h
  refine ⟨C, H₀, fun R hR out large => h R hR (fun z => out ?_) large⟩
  rw [← ideal]
  change aeval y (MvPolynomial.map (Int.castRingHom ArticleI.K) R) = 0
  rw [aeval_def, eval₂_map, ← z, aeval_def]
  exact congrArg (fun f => eval₂ f y R) (Subsingleton.elim _ _)

end
end CandidateI.Orbits.MarkedBound
