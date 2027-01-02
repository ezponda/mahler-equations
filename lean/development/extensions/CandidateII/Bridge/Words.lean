import CandidateII.Bridge.HolomorphicMain

/-!
# The solution of (1.2) as a sum over words

Article II, Section 1.1: "expand `F` as a sum over words in the substitutions, multiplying successive weights and evaluating `g` at the
endpoint. On `|z| ≤ r₀ < 1` and on compact sets of parameters the terms of length `k` have absolute sum at most `C₀^{k+1} r₀^{q^k}`."

* `wordTerm`: the term of a word, for any finite list of weights and dilations.
* `word_expansion`: the series over all words converges absolutely and its sum is the solution.
* `word_bound`: the printed bound, uniform for `|z| ≤ r₀` and for the parameters in a compact set.

Only Mathlib and the definitions and lemmas of this development are used.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace CandidateII.Bridge

section Words

variable {ι : Type}

/-- The term of the word `W = (d₁, …, d_k)` at `z`: the product of the successive weights and the value of `g` at the endpoint,
`a_{d₁}(z) a_{d₂}(z^{m₁}) ⋯ a_{d_k}(z^{m₁ ⋯ m_{k-1}}) g(z^{m₁ ⋯ m_k})`, where `m_i` is the dilation of `d_i`. -/
def wordTerm (a : ι → ℂ → ℂ) (m : ι → ℕ) (g : ℂ → ℂ) : (k : ℕ) → (Fin k → ι) → ℂ → ℂ
  | 0, _, z => g z
  | k + 1, W, z => a (W 0) z * wordTerm a m g k (Fin.tail W) (z ^ m (W 0))

theorem wordTerm_cons (a : ι → ℂ → ℂ) (m : ι → ℕ) (g : ℂ → ℂ) (k : ℕ) (d : ι) (W : Fin k → ι) (z : ℂ) :
    wordTerm a m g (k + 1) (Fin.cons d W) z = a d z * wordTerm a m g k W (z ^ m d) := by
  simp [wordTerm]

variable [Fintype ι]

theorem sum_words_succ {M : Type} [AddCommMonoid M] {k : ℕ} (φ : (Fin (k + 1) → ι) → M) :
    ∑ W, φ W = ∑ d, ∑ W : Fin k → ι, φ (Fin.cons d W) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The terms of length `k`, when the weights are bounded and `g(z) = O(z)`. -/
theorem sum_norm_wordTerm_le {a : ι → ℂ → ℂ} {m : ι → ℕ} {g : ℂ → ℂ} {q : ℕ} (hq : q ≠ 0) (hm : ∀ d, q ≤ m d) {A G r : ℝ} (hr : r ≤ 1)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (ha : ∀ z, ‖z‖ ≤ r → ∑ d, ‖a d z‖ ≤ A) (hg : ∀ z, ‖z‖ ≤ r → ‖g z‖ ≤ G * ‖z‖) (k : ℕ) :
    ∀ z, ‖z‖ ≤ r → ∑ W : Fin k → ι, ‖wordTerm a m g k W z‖ ≤ A ^ k * G * ‖z‖ ^ q ^ k := by
  induction k with
  | zero =>
    intro z hz
    simpa [wordTerm] using hg z hz
  | succ k ih =>
    intro z hz
    have z1 : ‖z‖ ≤ 1 := hz.trans hr
    rw [sum_words_succ]
    calc ∑ d, ∑ W : Fin k → ι, ‖wordTerm a m g (k + 1) (Fin.cons d W) z‖
        = ∑ d, ‖a d z‖ * ∑ W : Fin k → ι, ‖wordTerm a m g k W (z ^ m d)‖ :=
          Finset.sum_congr rfl fun d _ => by simp_rw [wordTerm_cons, norm_mul, Finset.mul_sum]
      _ ≤ ∑ d, ‖a d z‖ * (A ^ k * G * ‖z‖ ^ q ^ (k + 1)) := by
          refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have md : m d ≠ 0 := fun h => hq (Nat.le_zero.mp (h ▸ hm d))
          refine (ih (z ^ m d) ?_).trans ?_
          · rw [norm_pow]
            exact (pow_le_of_le_one (norm_nonneg _) z1 md).trans hz
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [norm_pow, ← pow_mul, pow_succ']
            exact pow_le_pow_of_le_one (norm_nonneg _) z1 (Nat.mul_le_mul_right _ (hm d))
      _ = (∑ d, ‖a d z‖) * (A ^ k * G * ‖z‖ ^ q ^ (k + 1)) := (Finset.sum_mul _ _ _).symm
      _ ≤ A * (A ^ k * G * ‖z‖ ^ q ^ (k + 1)) := mul_le_mul_of_nonneg_right (ha z hz) (by positivity)
      _ = A ^ (k + 1) * G * ‖z‖ ^ q ^ (k + 1) := by ring

/-- One step of the expansion. -/
theorem sum_wordTerm_step {a : ι → ℂ → ℂ} {m : ι → ℕ} (hm : ∀ d, m d ≠ 0) {f g : ℂ → ℂ}
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z + ∑ d, a d z * f (z ^ m d)) (k : ℕ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∑ W : Fin k → ι, wordTerm a m f k W z =
      ∑ W : Fin k → ι, wordTerm a m g k W z + ∑ W : Fin (k + 1) → ι, wordTerm a m f (k + 1) W z := by
  induction k with
  | zero =>
    intro z hz
    rw [sum_words_succ]
    simpa [wordTerm] using he z hz
  | succ k ih =>
    intro z hz
    rw [sum_words_succ, sum_words_succ, sum_words_succ (k := k + 1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [wordTerm_cons, ← Finset.mul_sum]
    rw [ih (z ^ m d), mul_add]
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (hm d)

omit [Fintype ι] in
/-- The majorant `C^{k+1} r^{q^k}` is summable. -/
theorem summable_majorant {C r : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ r) (h1 : r < 1) {q : ℕ} (hq : 2 ≤ q) :
    Summable fun k : ℕ => C ^ (k + 1) * r ^ q ^ k := by
  have lim : Tendsto (fun k : ℕ => C * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [lim.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with k hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have e : q ^ k + k ≤ q ^ (k + 1) := by
    have h2 : k ≤ q ^ k := (Nat.lt_pow_self (by omega)).le
    calc q ^ k + k ≤ q ^ k * 2 := by omega
      _ ≤ q ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hq
  calc C ^ (k + 1 + 1) * r ^ q ^ (k + 1) ≤ C ^ (k + 1 + 1) * r ^ (q ^ k + k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le e) (by positivity)
    _ = C * r ^ k * (C ^ (k + 1) * r ^ q ^ k) := by ring
    _ ≤ 1 / 2 * (C ^ (k + 1) * r ^ q ^ k) := mul_le_mul_of_nonneg_right hk (by positivity)

omit [Fintype ι] in
/-- A function that is holomorphic on the unit disc and vanishes at `0` is `O(z)` on each smaller closed disc. -/
theorem linear_bound {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (Metric.ball 0 1)) (h0 : h 0 = 0) {r : ℝ} (hr : r < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z, ‖z‖ ≤ r → ‖h z‖ ≤ G * ‖z‖ := by
  have hds : DifferentiableOn ℂ (dslope h 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (by simp))).mpr hd
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hds.continuousOn.mono (Metric.closedBall_subset_ball hr))
  refine ⟨max G 0, le_max_right _ _, fun z hz => ?_⟩
  have e : h z = z * dslope h 0 z := by
    have := sub_smul_dslope h 0 z
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  rw [e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hG z (by simpa using hz)).trans (le_max_left _ _)) (norm_nonneg _)

/-- The expansion over words of a solution of `f = g + ∑ a_d f(z^{m_d})`. -/
theorem hasSum_wordTerm {a : ι → ℂ → ℂ} {m : ι → ℕ} {q : ℕ} (hq : 2 ≤ q) (hm : ∀ d, q ≤ m d) {f g : ℂ → ℂ}
    (ha : ∀ r < 1, ∃ A : ℝ, 0 ≤ A ∧ ∀ z, ‖z‖ ≤ r → ∑ d, ‖a d z‖ ≤ A)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (f0 : f 0 = 0) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (g0 : g 0 = 0)
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z + ∑ d, a d z * f (z ^ m d)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun W : Σ k, (Fin k → ι) => ‖wordTerm a m g W.1 W.2 z‖) ∧
      HasSum (fun W : Σ k, (Fin k → ι) => wordTerm a m g W.1 W.2 z) (f z) := by
  obtain ⟨A, hA, ha⟩ := ha ‖z‖ hz
  -- the terms of length `k` are summable, for `g` and for `f`
  have major {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (Metric.ball 0 1)) (h0 : h 0 = 0) :
      Summable fun k => ∑ W : Fin k → ι, ‖wordTerm a m h k W z‖ := by
    obtain ⟨G, hG, hg⟩ := linear_bound hd h0 hz
    refine Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun k => ?_)
      (summable_majorant (C := max A G) (hA.trans (le_max_left _ _)) (norm_nonneg z) hz hq)
    refine (sum_norm_wordTerm_le (by omega) hm hz.le hA hG ha hg k z le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hA (le_max_left _ _) k) (le_max_right _ _) hG (by positivity)
  have sg : Summable (fun W : Σ k, (Fin k → ι) => ‖wordTerm a m g W.1 W.2 z‖) := by
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun k => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype] using major hg g0
  refine ⟨sg, ?_⟩
  have h1 := (sg.of_norm.hasSum.sigma fun k => hasSum_fintype _).tendsto_sum_nat
  have rest : Tendsto (fun n => ∑ W : Fin n → ι, wordTerm a m f n W z) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_sum_le _ _) (major hf f0).tendsto_atTop_zero
  have part (n : ℕ) : ∑ k ∈ Finset.range n, ∑ W : Fin k → ι, wordTerm a m g k W z = f z - ∑ W : Fin n → ι, wordTerm a m f n W z := by
    induction n with
    | zero => simp [wordTerm]
    | succ n ih =>
      have s := sum_wordTerm_step (fun d => by have := hm d; omega) he n z (by simpa using hz)
      rw [Finset.sum_range_succ, ih, s]
      ring
  have h2 : Tendsto (fun n => ∑ k ∈ Finset.range n, ∑ W : Fin k → ι, wordTerm a m g k W z) atTop (𝓝 (f z)) := by
    simp_rw [part]
    simpa using tendsto_const_nhds.sub rest
  rw [← tendsto_nhds_unique h1 h2]
  exact sg.of_norm.hasSum

end Words

section Equation

open II106 II107

variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

/-- The term at `z` of a word in the letters of (1.2), for the parameters `x = (v, w)`. The letter `d` stands for the substitution `z ↦ z^{qd}`; its
weight is `A + w D` for `d = 1`, `v B` for `d = ℓ` and `ℓ P_d` for the other letters. -/
def solutionTerm (t : Data l q I G) (c : I) (g : G c) (x : ℂ × ℂ) (k : ℕ) (W : Fin k → alphabet t c) (z : ℂ) : ℂ :=
  wordTerm (fun (d : alphabet t c) z => Polynomial.aeval z (weight t c x d)) (fun d => q * d)
    (fun z => Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g) k W z

omit hp in
theorem aeval_weight (t : Data l q I G) (c : I) (x : ℂ × ℂ) (d : ℕ) (z : ℂ) :
    Polynomial.aeval z (weight t c x d) = if d = 1 then Polynomial.aeval z (t.A c) + x.2 * Polynomial.aeval z (t.D c)
      else if d = l then x.1 * Polynomial.aeval z (t.B c) else l * Polynomial.aeval z (t.P c d) := by
  unfold weight
  split_ifs <;> simp [eval_liftP]

/-- The equation (1.2), with one sum over the letters. -/
theorem DiscSolution.sum_letters {t : Data l q I G} {c : I} {g : G c} {v w : ℂ} {f : ℂ → ℂ} (h : DiscSolution t c g v w f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g +
      ∑ d : alphabet t c, Polynomial.aeval z (weight t c (v, w) d) * f (z ^ (q * (d : ℕ))) := by
  have hl : l ≠ 1 := hp.out.ne_one
  have n1 : 1 ∉ insert l (t.more c) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hl.symm, fun h1 => absurd ((t.ok c).2.2.2.1 1 h1).1 (lt_irrefl _)⟩
  have n2 : l ∉ t.more c := fun h1 => by
    have := ((t.ok c).2.2.2.1 l h1).2.1
    exact hl (this.eq_one_of_dvd (dvd_mul_left l q))
  rw [Finset.sum_coe_sort (alphabet t c) fun d => Polynomial.aeval z (weight t c (v, w) d) * f (z ^ (q * d)), alphabet,
    Finset.sum_insert n1, Finset.sum_insert n2, h.equation z hz]
  have w3 : ∑ d ∈ t.more c, Polynomial.aeval z (weight t c (v, w) d) * f (z ^ (q * d)) =
      l * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * f (z ^ (q * d)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have d1 : d ≠ 1 := fun e => n1 (Finset.mem_insert_of_mem (e ▸ hd))
    have d2 : d ≠ l := fun e => n2 (e ▸ hd)
    rw [aeval_weight, ite_eq_right d1, ite_eq_right d2, mul_assoc]
  rw [w3, aeval_weight, aeval_weight, ite_eq_left rfl, ite_eq_right hl, ite_eq_left rfl, mul_one]
  ring

omit hp in
theorem input_differentiableOn (t : Data l q I G) (c : I) (g : G c) :
    DifferentiableOn ℂ (fun z : ℂ => Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g) (Metric.ball 0 1) := by
  refine (Polynomial.differentiable_aeval (t.p c g)).differentiableOn.div (by fun_prop) fun z hz => pow_ne_zero _ fun e => ?_
  have ha : t.a c g ≠ 0 := ((t.ok c).2.2.2.2 g).2.2.1.ne'
  have h1 : ‖z ^ t.a c g‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (by simpa using hz) ha
  rw [← sub_eq_zero.mp e, norm_one] at h1
  exact lt_irrefl _ h1

omit hp in
theorem input_zero (t : Data l q I G) (c : I) (g : G c) :
    Polynomial.aeval (0 : ℂ) (t.p c g) / (1 - (0 : ℂ) ^ t.a c g) ^ t.b c g = 0 := by
  have h := ((t.ok c).2.2.2.2 g).2.1
  rw [← Polynomial.coeff_zero_eq_eval_zero] at h
  rw [← Polynomial.coeff_zero_eq_aeval_zero', h, map_zero, zero_div]

omit hp in
/-- The weights are bounded for `|z| ≤ 1` and for the parameters in a compact set. -/
theorem weights_bound (t : Data l q I G) (c : I) {P : Set (ℂ × ℂ)} (hP : IsCompact P) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ P, ∀ z : ℂ, ‖z‖ ≤ 1 → ∑ d : alphabet t c, ‖Polynomial.aeval z (weight t c x d)‖ ≤ A := by
  have cont : Continuous fun y : (ℂ × ℂ) × ℂ => ∑ d : alphabet t c, ‖Polynomial.aeval y.2 (weight t c y.1 d)‖ := by
    have cp (Q : Polynomial ℚ) : Continuous fun y : (ℂ × ℂ) × ℂ => Polynomial.aeval y.2 Q :=
      (Q.continuous_aeval (A := ℂ)).comp continuous_snd
    refine continuous_finsetSum _ fun d _ => Continuous.norm ?_
    simp_rw [aeval_weight]
    have cA := cp (t.A c)
    have cB := cp (t.B c)
    have cD := cp (t.D c)
    have cP := cp (t.P c d)
    split_ifs <;> fun_prop
  obtain ⟨A, hA⟩ := (hP.prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun x hx z hz => ((Real.le_norm_self _).trans (hA (x, z) ⟨hx, by simpa using hz⟩)).trans (le_max_left _ _)⟩

/-- **The expansion over words.** At each `|z| < 1` the series over all the words converges absolutely, and its sum is the solution of (1.2). -/
theorem word_expansion (t : Data l q I G) (hq : 2 ≤ q) {c : I} {g : G c} {v w : ℂ} {f : ℂ → ℂ} (h : DiscSolution t c g v w f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun W : Σ k, (Fin k → alphabet t c) => ‖solutionTerm t c g (v, w) W.1 W.2 z‖) ∧
      HasSum (fun W : Σ k, (Fin k → alphabet t c) => solutionTerm t c g (v, w) W.1 W.2 z) (f z) := by
  have letters (d : alphabet t c) : q ≤ q * (d : ℕ) := by
    refine Nat.le_mul_of_pos_right _ ?_
    rcases Finset.mem_insert.mp d.2 with h1 | h1
    · omega
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · rw [h1]; exact hp.out.pos
    · exact (((t.ok c).2.2.2.1 _ h1).1).le
  refine hasSum_wordTerm hq letters (fun r hr => ?_) h.holomorphic h.zero (input_differentiableOn t c g) (input_zero t c g)
    (fun z hz => h.sum_letters hz) (by simpa using hz)
  obtain ⟨A, hA, hb⟩ := weights_bound t c (isCompact_singleton (x := (v, w)))
  exact ⟨A, hA, fun z hz => hb _ rfl z (hz.trans hr.le)⟩

/-- **The printed bound.** On `|z| ≤ r₀ < 1` and for the parameters in a compact set the terms of length `k` have absolute sum at most
`C₀^{k+1} r₀^{q^k}`. -/
theorem word_bound (t : Data l q I G) (hq : 2 ≤ q) (c : I) (g : G c) {P : Set (ℂ × ℂ)} (hP : IsCompact P) {r₀ : ℝ} (h1 : r₀ < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x ∈ P, ∀ z : ℂ, ‖z‖ ≤ r₀ → ∀ k : ℕ,
      ∑ W : Fin k → alphabet t c, ‖solutionTerm t c g x k W z‖ ≤ C₀ ^ (k + 1) * r₀ ^ q ^ k := by
  obtain ⟨A, hA, hb⟩ := weights_bound t c hP
  obtain ⟨B, hB, hg⟩ := linear_bound (input_differentiableOn t c g) (input_zero t c g) h1
  have letters (d : alphabet t c) : q ≤ q * (d : ℕ) := by
    refine Nat.le_mul_of_pos_right _ ?_
    rcases Finset.mem_insert.mp d.2 with h1 | h1
    · omega
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · rw [h1]; exact hp.out.pos
    · exact (((t.ok c).2.2.2.1 _ h1).1).le
  refine ⟨max 1 (max A B), lt_max_of_lt_left one_pos, fun x hx z hz k => ?_⟩
  have hC : 0 ≤ max 1 (max A B) := zero_le_one.trans (le_max_left _ _)
  refine (sum_norm_wordTerm_le (by omega) letters h1.le hA hB (fun z hz => hb x hx z (hz.trans h1.le)) hg k z hz).trans ?_
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hA ((le_max_left _ _).trans (le_max_right _ _)) k) ((le_max_right _ _).trans (le_max_right _ _)) hB (by positivity)

end Equation

end CandidateII.Bridge
