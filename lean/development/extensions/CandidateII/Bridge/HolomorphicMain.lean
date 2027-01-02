import CandidateII.Bridge.HolomorphicExists

/-!
# The holomorphic solution for fixed parameters, and the rank assertion of the Main Theorem

Article II, Section 1.1 and the Main Theorem.

* `unique_at_parameters`: for fixed complex `v, w` the equation (1.2) has at most one solution that is holomorphic in `z` on the unit
  disc and vanishes at `0`.
* `HolomorphicSolution.of_pointwise`: if `Φ(·, v, w)` is that solution for all `(v, w)` near a node, then `Φ` is holomorphic in the three
  variables together. So joint holomorphy is a conclusion, as in the article, and not an additional hypothesis.
* `main_holomorphic_rank`: the second assertion of the Main Theorem (rank and ideal) for the holomorphic solutions.

The input is the same as for the Main Theorem: the commutative algebra of Appendix A for the third item, and Mathlib for the others.
-/

set_option autoImplicit false
noncomputable section

open II105 II106 II107 Matrix MvPolynomial

namespace CandidateII.Bridge

section Parameters

variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

/-- The equation (1.2) for a function of `z`, at fixed values of the parameters, with its condition at `0`. -/
structure DiscSolution (t : Data l q I G) (c : I) (g : G c) (v w : ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f (Metric.ball 0 1)
  zero : f 0 = 0
  equation : ∀ z ∈ Metric.ball (0 : ℂ) 1,
    f z = Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g +
      (Polynomial.aeval z (t.A c) + w * Polynomial.aeval z (t.D c)) * f (z ^ q) +
      v * Polynomial.aeval z (t.B c) * f (z ^ (q * l)) +
      l * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * f (z ^ (q * d))

/-- For fixed parameters the solution is unique. -/
theorem unique_at_parameters (t : Data l q I G) (hq : 2 ≤ q) {c : I} {g : G c} {v w : ℂ} {f f' : ℂ → ℂ}
    (h : DiscSolution t c g v w f) (h' : DiscSolution t c g v w f') : Set.EqOn f f' (Metric.ball 0 1) := by
  have hl : l ≠ 1 := hp.out.ne_one
  have n1 : 1 ∉ insert l (t.more c) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hl.symm, fun h1 => absurd ((t.ok c).2.2.2.1 1 h1).1 (lt_irrefl _)⟩
  have n2 : l ∉ t.more c := fun h1 => by
    have := ((t.ok c).2.2.2.1 l h1).2.1
    exact hl (this.eq_one_of_dvd (dvd_mul_left l q))
  have bound (P : Polynomial ℂ) : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖Polynomial.aeval z P‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (P.continuous_aeval (A := ℂ)).continuousOn
    exact ⟨M, fun z hz => hM z (by simpa using hz.le)⟩
  intro z hz
  refine sub_eq_zero.mp (eq_zero_of_homogeneous_sum (alphabet t c) (m := fun d => q * d) (fun d hd => letter t c hq d hd)
    (a := fun d z => Polynomial.aeval z (weight t c (v, w) d)) (fun d _ => bound _) (W := fun z => f z - f' z)
    (h.holomorphic.sub h'.holomorphic) (by simp only [h.zero, h'.zero, sub_zero]) ?_ (by simpa using hz))
  intro z hz
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have w1 : Polynomial.aeval z (weight t c (v, w) 1) = Polynomial.aeval z (t.A c) + w * Polynomial.aeval z (t.D c) := by
    simp [weight, eval_liftP]
  have w2 : Polynomial.aeval z (weight t c (v, w) l) = v * Polynomial.aeval z (t.B c) := by simp [weight, eval_liftP, hl]
  have w3 : ∑ d ∈ t.more c, Polynomial.aeval z (weight t c (v, w) d) * (f (z ^ (q * d)) - f' (z ^ (q * d))) =
      l * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * (f (z ^ (q * d)) - f' (z ^ (q * d))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have d1 : d ≠ 1 := fun e => n1 (Finset.mem_insert_of_mem (e ▸ hd))
    have d2 : d ≠ l := fun e => n2 (e ▸ hd)
    simp [weight, eval_liftP, d1, d2, mul_assoc]
  rw [alphabet, Finset.sum_insert n1, Finset.sum_insert n2, w1, w2, w3, h.equation z hz', h'.equation z hz', mul_one]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

omit hp in
/-- A jointly holomorphic solution is a solution for each value of the parameters. -/
theorem HolomorphicSolution.at_parameters {t : Data l q I G} {c : I} {g : G c} {v₀ w₀ : ℂ} {ρ : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ}
    (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) {v w : ℂ} (hv : v ∈ Metric.ball v₀ ρ) (hw : w ∈ Metric.ball w₀ ρ) :
    DiscSolution t c g v w (fun z => Φ z v w) := by
  refine ⟨fun z hz => ?_, h.zero v hv w hw, fun z hz => h.equation z hz v hv w hw⟩
  exact (AnalyticAt.comp (f := fun z : ℂ => ((z, v), w)) (h.holomorphic ((z, v), w) ⟨⟨hz, hv⟩, hw⟩)
    ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)).differentiableAt.differentiableWithinAt

/-- **Joint holomorphy is automatic.** If `Φ(·, v, w)` is the solution of (1.2) for all `(v, w)` in a polydisc, then `Φ` is holomorphic in
the three variables together. -/
theorem HolomorphicSolution.of_pointwise (t : Data l q I G) (hq : 2 ≤ q) {c : I} {g : G c} {v₀ w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {Φ : ℂ → ℂ → ℂ → ℂ} (h : ∀ v ∈ Metric.ball v₀ ρ, ∀ w ∈ Metric.ball w₀ ρ, DiscSolution t c g v w (fun z => Φ z v w)) :
    HolomorphicSolution t c g v₀ w₀ ρ Φ := by
  obtain ⟨Ψ, hΨ⟩ := exists_holomorphicSolution t hq c g
  have k := hΨ v₀ w₀ ρ hρ
  refine ⟨hρ, ?_, fun v hv w hw => (h v hv w hw).zero, fun z hz v hv w hw => (h v hv w hw).equation z hz⟩
  refine AnalyticOnNhd.congr ((Metric.isOpen_ball.prod Metric.isOpen_ball).prod Metric.isOpen_ball) k.holomorphic ?_
  rintro ⟨⟨z, v⟩, w⟩ ⟨⟨hz, hv⟩, hw⟩
  exact unique_at_parameters t hq (k.at_parameters hv hw) (h v hv w hw) hz

end Parameters

section Rank

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

/-- **Main Theorem, second assertion, for the holomorphic solutions.** `val H z` is the number that the observation `z` prescribes at the
level `H`, read from the Taylor coefficients of the holomorphic solution. -/
theorem main_holomorphic_rank {k L : Type} [Field k] [IsAlgClosed k] [CharP k l] [NormedField L] [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) k]
    [Algebra.IsAlgebraic (ZMod l) k] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
    (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K) (hq : 2 ≤ q) (hql : Nat.Coprime q l) (test : tests k t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (ρ : ∀ b : Block N, G b.1 → ℝ) (Φ : ∀ b : Block N, G b.1 → ℂ → ℂ → ℂ → ℂ)
    (sol : ∀ b g, HolomorphicSolution t b.1 g (algebraMap K ℂ b.2.val.1) (algebraMap K ℂ b.2.val.2) (ρ b g) (Φ b g))
    (val : ℕ → Index q G N → ℂ)
    (hval : ∀ H z, val H z = eulerDeriv^[z.val.2.2.2.1]
      (taylor (Φ z.val.1 z.val.2.1) (algebraMap K ℂ z.val.1.2.val.1) (algebraMap K ℂ z.val.1.2.val.2) z.val.2.2.2.2.1 z.val.2.2.2.2.2)
        (algebraMap K ℂ α ^ (q ^ H * z.val.2.2.1)))
    (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ) :
    (∃ H, ∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) ∧
    ∀ H, (∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) →
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        (∀ a, ∃ k, (e a).val.1 = (z k).val.1) ∧
        (∀ k, let R := II105.advance (row t N α) (i k) (z k) (H - i k)
          b k = R.1 ∧ (∀ a, M k a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        (∀ k, val (i k) (z k) = algebraMap K ℂ (b k) + ∑ a, algebraMap K ℂ (M k a) * val H (e a)) ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun k => val (i k) (z k))) = M.rank ∧
        RingHom.ker (aeval (R := K) fun k => val (i k) (z k)) =
          Ideal.span {p | ∃ lam : Fin m → K, M.transpose *ᵥ lam = 0 ∧ p = ∑ k, C (lam k) * (X k - C (b k))} := by
  let F (b : Block N) (g : G b.1) : Germ K := (II107.unique t b.1 b.2.val g hq).choose
  have hF (b : Block N) (g : G b.1) : solves t b.1 b.2.val g (F b g) := (II107.unique t b.1 b.2.val g hq).choose_spec.1
  have e : val = II106.valAt N α F := by
    funext H z
    obtain ⟨⟨b, g, n, k, r, s⟩, hn⟩ := z
    rw [hval]
    exact (valAt_eq t hq N α hz F H b g n k r s hn (hF b g) (sol b g)).symm
  rw [e]
  exact (II204.main204 t N j α hq hql test ha hz nodes F hF).2 m z i

end Rank

end CandidateII.Bridge
