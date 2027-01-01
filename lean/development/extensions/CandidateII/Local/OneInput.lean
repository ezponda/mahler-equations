import CandidateII.Local.Remarks

/-!
# A single input without further substitutions (Article II, remark after the Main Theorem)

Printed sentence (opening.tex, after `ext:class`): "With a single input and no further substitutions, taking
`j = r = s = 0` gives independence of the values at all labels prime to `q` under (1.3)."

`values_of_one_input` states it for the function: `F` is holomorphic on the open unit disc, `F(0) = 0` and
`F(z) = g(z) + (A(z) + w D(z)) F(z^q) + v B(z) F(z^{qℓ})`. Under (R1)-(R3), at a permitted node `(v,w)`, and if the
pivot condition holds at `α` for this node, the numbers `F(α^n)`, `n ≥ 1`, `(n,q) = 1`, are algebraically
independent over `K`. The other modules state cases with special weights or inputs (`II177.specialize204` under
(H1)-(H3), `Zeros.zero_test` for `Ā = 1 - z`).
-/

set_option autoImplicit false

open II105 II106 II107 PowerSeries
open CandidateII.Bridge

noncomputable section
namespace CandidateII.Local

section Function
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {q ℓ : ℕ} [hp : Fact ℓ.Prime] {I : Type}
  {G : I → Type} (t : Data ℓ q I G) (c : I) (x : K × K) (g : G c)

/-- The input `g = p/(1-z^a)^b` as a function on the disc. -/
def inputValue (z : ℂ) : ℂ := Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g

theorem atVal_rational_input {z : ℂ} (hz : ‖z‖ < 1) :
    atVal z (II107.input t K c g) (inputValue t c g z) := by
  have cv : conv z (II107.input t K c g) := inputConv t c g hz
  have ha := ((t.ok c).2.2.2.2 g).2.2.1
  have hd : (1 - z ^ t.a c g) ^ t.b c g ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun he => ?_)
    have lt := pow_lt_one₀ (norm_nonneg _) hz ha.ne'
    rw [← norm_pow, ← he, norm_one] at lt
    exact lt.false
  have h := ev_mul cv (atVal_aeval z ((1 - Polynomial.X ^ t.a c g : Polynomial K) ^ t.b c g)).1
  rw [Zeros.input_mul, (atVal_aeval z _).2, (atVal_aeval z _).2] at h
  refine ⟨cv, (eq_div_iff hd).mpr ?_⟩
  simpa [liftP] using h.symm

omit hp in
theorem aeval_weight_one (z : ℂ) : Polynomial.aeval z (weight t c x 1) =
    Polynomial.aeval z (t.A c) + algebraMap K ℂ x.2 * Polynomial.aeval z (t.D c) := by
  simp [weight, liftP]

theorem aeval_weight_long (z : ℂ) : Polynomial.aeval z (weight t c x ℓ) =
    algebraMap K ℂ x.1 * Polynomial.aeval z (t.B c) := by
  simp [weight, liftP, hp.out.ne_one]

/-- The sum of the formal solution satisfies the equation on the disc. -/
theorem solution_equation (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (more : t.more c = ∅) {Φ : Germ K}
    (sol : solves t c x g Φ) {z : ℂ} (hz : ‖z‖ < 1) :
    fn (hassePair 0 0 Φ) z = inputValue t c g z +
      (Polynomial.aeval z (weight t c x 1) * fn (hassePair 0 0 Φ) (z ^ q) +
        Polynomial.aeval z (weight t c x ℓ) * fn (hassePair 0 0 Φ) (z ^ (q * ℓ))) := by
  have hq0 : q ≠ 0 := by omega
  have hqℓ0 : q * ℓ ≠ 0 := Nat.mul_ne_zero hq0 hp.out.ne_zero
  have hd : Disc (hassePair 0 0 Φ) := disc_of_solves t hq sol 0 0
  have pw (n : ℕ) (hn : n ≠ 0) : ‖z ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hn
  have eq : hassePair 0 0 Φ = II107.input t K c g +
      ((weight t c x 1).toPowerSeries * expand q hq0 (hassePair 0 0 Φ) +
        (weight t c x ℓ).toPowerSeries * expand (q * ℓ) hqℓ0 (hassePair 0 0 Φ)) := by
    refine (Zeros.formal_equation t c x g hq hqℓ sol).trans (congrArg _ ?_)
    have h1 : (Zeros.letterOne q) ≠ Zeros.letterLong hqℓ := fun h =>
      hp.out.ne_one (congrArg Subtype.val h).symm
    have hS : Zeros.letters t c = {Zeros.letterOne q, Zeros.letterLong hqℓ} := by
      ext d
      rw [Zeros.mem_letters, alphabet, more]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.insert_empty, Subtype.ext_iff,
        Zeros.letterOne, Zeros.letterLong]
    rw [Finset.sum_congr hS (fun _ _ => rfl), Finset.sum_pair h1]
    simp only [II222.series, Zeros.letterOne, Zeros.letterLong, mul_one]
  have h1 : atVal z (expand q hq0 (hassePair 0 0 Φ)) (fn (hassePair 0 0 Φ) (z ^ q)) :=
    atVal.expandAt q hq0 ⟨hd _ (pw q hq0), rfl⟩
  have h2 : atVal z (expand (q * ℓ) hqℓ0 (hassePair 0 0 Φ)) (fn (hassePair 0 0 Φ) (z ^ (q * ℓ))) :=
    atVal.expandAt (q * ℓ) hqℓ0 ⟨hd _ (pw _ hqℓ0), rfl⟩
  have h := (atVal_rational_input t c g hz).add
    (((atVal_aeval z (weight t c x 1)).mul h1).add ((atVal_aeval z (weight t c x ℓ)).mul h2))
  have h3 := h.2
  rw [← eq] at h3
  exact h3

/-- A holomorphic solution is the sum of the formal solution. -/
theorem eqOn_solution (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (more : t.more c = ∅) {Φ : Germ K}
    (sol : solves t c x g Φ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hF0 : F 0 = 0)
    (eqF : ∀ z : ℂ, ‖z‖ < 1 → F z = inputValue t c g z +
      (Polynomial.aeval z (weight t c x 1) * F (z ^ q) + Polynomial.aeval z (weight t c x ℓ) * F (z ^ (q * ℓ)))) :
    Set.EqOn F (fn (hassePair 0 0 Φ)) (Metric.ball 0 1) := by
  have bound (P : Polynomial K) : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖Polynomial.aeval z P‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (P.continuous_aeval (A := ℂ)).continuousOn
    exact ⟨M, fun z hz => hM z (by simpa using hz.le)⟩
  obtain ⟨MA, hA⟩ := bound (weight t c x 1)
  obtain ⟨MB, hB⟩ := bound (weight t c x ℓ)
  have hd : Disc (hassePair 0 0 Φ) := disc_of_solves t hq sol 0 0
  have f0 : fn (hassePair 0 0 Φ) 0 = 0 := by
    rw [fn_zero, sol.1 0 0, map_zero]
  intro z hz
  have hqℓ2 : 2 ≤ q * ℓ := hq.trans (Nat.le_mul_of_pos_right _ hp.out.pos)
  have key := eq_zero_of_homogeneous (W := fun w => F w - fn (hassePair 0 0 Φ) w) (M := max MA MB) hq hqℓ2
    (fun w hw => (hA w hw).trans (le_max_left _ _)) (fun w hw => (hB w hw).trans (le_max_right _ _))
    (hF.sub (differentiableOn_fn hd)) (by simp only [hF0, f0, sub_zero])
    (fun w hw => by
      rw [eqF w hw, solution_equation t c x g hq hqℓ more sol hw]
      ring) (show ‖z‖ < 1 by simpa using hz)
  exact sub_eq_zero.mp key

end Function

section Values
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
  {q ℓ : ℕ} [hp : Fact ℓ.Prime] {I : Type} {G : I → Type} [∀ c, Nonempty (G c)]

/-- **Remark after the Main Theorem: a single input without further substitutions.** For the index `c`, the input
`g = p/(1-z^a)^b` and a permitted node `(v,w)`, let `F` be holomorphic on the open unit disc with `F(0) = 0` and
`F(z) = g(z) + (A(z) + w D(z)) F(z^q) + v B(z) F(z^{qℓ})`. If (R1)-(R3) and the pivot condition (1.3) at `α` hold,
the values `F(α^n)`, `n ≥ 1`, `(n,q) = 1`, are algebraically independent over `K`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` is any algebraic closure of `ℚ` with a map to `ℂ`. The data `t` may contain other indices and
inputs; a list with one index and one input is the case `I = G c = Unit`. -/
theorem values_of_one_input (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (c : I) (g : G c)
    -- no further substitutions
    (more : t.more c = ∅)
    -- the embedding and the permitted node
    (j : K →+* PadicAlgCl ℓ) (v w : K) (permitted : ‖j v‖ = 1 ∧ ‖j w‖ < 1)
    -- the solution
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hF0 : F 0 = 0)
    (eqF : ∀ z : ℂ, ‖z‖ < 1 → F z =
      Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g +
        (Polynomial.aeval z (t.A c) + algebraMap K ℂ w * Polynomial.aeval z (t.D c)) * F (z ^ q) +
        algebraMap K ℂ v * Polynomial.aeval z (t.B c) * F (z ^ (q * ℓ)))
    -- the point and the pivot condition (1.3)
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    (piv : ∀ i, LevelCondition t c (v, w) α i) :
    AlgebraicIndependent K
      (fun n : {n : ℕ // 0 < n ∧ Nat.Coprime n q} => F (algebraMap K ℂ α ^ n.val)) := by
  let N : I → Set (K × K) := fun i => {y | i = c ∧ y = (v, w)}
  have ex : ∀ (b : Block N) (g' : G b.1), ∃ F' : Germ K, solves t b.1 b.2.val g' F' :=
    fun b g' => (II107.unique t b.1 b.2.val g' hq).exists
  choose Φ hΦ using ex
  let b0 : Block N := ⟨c, ⟨(v, w), rfl, rfl⟩⟩
  have piv' : ∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
      (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0 := by
    rintro ⟨i, y, h1, h2⟩ k
    subst h1
    subst h2
    exact piv k
  have H := Principal.main_theorem_independence hq hqℓ t residual j N
    (by rintro i y ⟨rfl, rfl⟩; exact permitted) Φ hΦ α hα0 hα1 piv'
  let e : {n : ℕ // 0 < n ∧ Nat.Coprime n q} → Index q G N := fun n => ⟨⟨b0, g, n.val, 0, 0, 0⟩, n.property⟩
  have he : Function.Injective e := fun n n' h =>
    Subtype.ext (congrArg (fun u : Index q G N => u.val.2.2.1) h)
  have same := eqOn_solution t c (v, w) g hq hqℓ more (hΦ b0 g) hF hF0 (fun z hz => by
    rw [eqF z hz, aeval_weight_one, aeval_weight_long, inputValue]
    ring)
  convert H.comp e he using 1
  funext n
  have hn : ‖algebraMap K ℂ α ^ n.val‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hα1 n.property.1.ne'
  rw [same (by simpa using hn)]
  simp only [fn, Function.comp_apply, e, II106.valAt, Function.iterate_zero, id, pow_zero, one_mul, pow_mul]

end Values

end CandidateII.Local
