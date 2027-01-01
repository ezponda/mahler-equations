import CandidateII.Zeros.Stopping
import CandidateII.Zeros.ValueTransport

/-!
# The example `A = (1-z)(1-3z)`, `B = 1 - 3^t z` (Article II, page 2 and Section 6.3)

`q = 2`, `ℓ = 3`, `t ≥ 1`, `F(z) = z/(1-z) + (1-z)(1-3z) F(z²) + (1-3^t z) F(z⁶)`.

* `candidate`: the only zero of `A` in `0 < |z| < 1` is `1/3`.
* `forbidden_iff`: there is a pair `A(β) = B(β^{3^k}) = 0` exactly when `t = 3^k` for some `k ≥ 0`.
* `independent_iff`: independence at every point holds exactly when `t` is not a power of three.
* `pivot_iff_even`: at `1/3` the long weight is a pivot at level zero exactly when `t` is even.
* `extra_letters_independent`: for `t = 3`, with a further term `3 F(z^{10})`, or with `3 F(z^{10}) + 3 (1-3z) F(z^{14})`,
  independence holds at every point, including all parameter derivatives, by the vertex `5`.
* `union_dependent`: for the solution `U` of Corollary 1.1 with `q = 2`, `ℓ = 3`, the values of `U` at the odd powers of
  `α` are independent, those of `V_2 U` too, and the two families together are dependent (end of Section 5.4).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II177 II195 II222
open CandidateII.Bridge (Qbar)

local instance factThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### The weights -/

/-- `A = (1-z)(1-3z)`. -/
def exA : Polynomial ℚ := (1 - Polynomial.X) * (1 - 3 * Polynomial.X)

/-- `B = 1 - 3^t z`. -/
def exB (t : ℕ) : Polynomial ℚ := 1 - 3 ^ t * Polynomial.X

theorem exA_eq : exA = liftInt ((1 - Polynomial.X) * (1 - 3 * Polynomial.X)) := by simp [exA, liftInt]

theorem exB_eq (t : ℕ) : exB t = liftInt (1 - 3 ^ t * Polynomial.X) := by simp [exB, liftInt]

theorem exA_good : good 3 exA := exA_eq ▸ II177.integral 3 _

theorem exB_good (t : ℕ) : good 3 (exB t) := exB_eq t ▸ II177.integral 3 _

theorem three_eq_zero : (3 : Polynomial (ZMod 3)) = 0 := by
  simpa using CharP.cast_eq_zero (Polynomial (ZMod 3)) 3

theorem exA_red : red (ZMod 3) exA = 1 - Polynomial.X := by
  rw [exA_eq, II177.reduce]
  simp [three_eq_zero]

theorem exB_red {t : ℕ} (ht : 1 ≤ t) : (red (ZMod 3) (exB t)).eval 1 ≠ 0 := by
  have h : red (ZMod 3) (exB t) = 1 := by
    rw [exB_eq, II177.reduce]
    simp [three_eq_zero, zero_pow (by omega : t ≠ 0)]
  rw [h]
  simp

theorem aeval_exA (z : ℂ) : Polynomial.aeval z exA = (1 - z) * (1 - 3 * z) := by
  have h : Polynomial.aeval z (3 : Polynomial ℚ) = 3 := map_ofNat _ 3
  simp [exA, h]

theorem aeval_exB (t : ℕ) (z : ℂ) : Polynomial.aeval z (exB t) = 1 - 3 ^ t * z := by
  have h : Polynomial.aeval z (3 : Polynomial ℚ) = 3 := map_ofNat _ 3
  simp [exB, h]

/-- The only candidate is `β = 1/3`. -/
theorem candidate (β : ℂ) : (0 < ‖β‖ ∧ ‖β‖ < 1 ∧ Polynomial.aeval β exA = 0) ↔ β = 1 / 3 := by
  rw [aeval_exA]
  constructor
  · rintro ⟨-, h1, h⟩
    rcases mul_eq_zero.mp h with h | h
    · rw [← sub_eq_zero.mp h, norm_one] at h1
      exact absurd h1 (lt_irrefl _)
    · rw [eq_div_iff (by norm_num), mul_comm]
      exact (sub_eq_zero.mp h).symm
  · rintro rfl
    norm_num

theorem exB_zero_iff (t e : ℕ) : Polynomial.aeval ((1 / 3 : ℂ) ^ e) (exB t) = 0 ↔ e = t := by
  rw [aeval_exB, sub_eq_zero, one_div, inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (by norm_num)), one_mul]
  constructor
  · intro h
    have h' : (3 : ℕ) ^ e = 3 ^ t := by exact_mod_cast h
    exact Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) h'
  · rintro rfl
    rfl

/-- **The test fails exactly when `t` is a power of three**, counting `1`: there is a pair `(β,k)` with
`A(β) = B(β^{3^k}) = 0`, `0 < |β| < 1`, exactly when `t = 3^k` for some `k ≥ 0`. -/
theorem forbidden_iff (t : ℕ) :
    (∃ (β : ℂ) (k : ℕ), 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ Polynomial.aeval β exA = 0 ∧
      Polynomial.aeval (β ^ (3 ^ k)) (exB t) = 0) ↔ ∃ k : ℕ, t = 3 ^ k := by
  constructor
  · rintro ⟨β, k, h0, h1, hA, hB⟩
    rw [(candidate β).mp ⟨h0, h1, hA⟩, exB_zero_iff] at hB
    exact ⟨k, hB.symm⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨h0, h1, hA⟩ := (candidate (1 / 3)).mpr rfl
    exact ⟨1 / 3, k, h0, h1, hA, (exB_zero_iff _ _).mpr rfl⟩

/-- **Independence at every point holds exactly when `t` is not a power of three** (page 2 and Section 6.3), `t ≥ 1`.

Uses: OpenAI library (through Theorem A.1). -/
theorem independent_iff {t : ℕ} (ht : 1 ≤ t) {F : ℂ → ℂ} (hF : IsSolution 2 3 exA (exB t) F) :
    (∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 → AlgebraicIndependent Qbar
      (fun u : ℕ × {n : ℕ // 0 < n ∧ Nat.Coprime n 2} => eulerDeriv^[u.1] F (α ^ u.2.val))) ↔
    ¬ ∃ k : ℕ, t = 3 ^ k := by
  rw [zero_test (le_refl 2) (by norm_num) exA_good (exB_good t) exA_red (exB_red ht) hF,
    forbidden_iff]

/-- For `t = 3^k` the failure occurs at `1/3` itself. Uses: OpenAI library. -/
theorem dependent_at_third (k : ℕ) {F : ℂ → ℂ} (hF : IsSolution 2 3 exA (exB (3 ^ k)) F) :
    ¬ AlgebraicIndependent Qbar
      (fun u : ℕ × {n : ℕ // 0 < n ∧ Nat.Coprime n 2} => eulerDeriv^[u.1] F ((1 / 3 : ℂ) ^ u.2.val)) := by
  obtain ⟨h0, h1, hA⟩ := (candidate (1 / 3)).mpr rfl
  exact failure_at_zero (le_refl 2) (by norm_num) exA_good (exB_good _) exA_red
    (exB_red (Nat.one_le_pow k 3 (by norm_num))) hF h0 h1 (k := k) hA ((exB_zero_iff _ _).mpr rfl)

/-- At `1/3` the short weight vanishes at the label `1`, and the long weight is nonzero at all the initial labels `n` (`n` odd)
exactly when `t` is even. -/
theorem pivot_iff_even (t : ℕ) : Polynomial.aeval (1 / 3 : ℂ) exA = 0 ∧
    ((∀ n : ℕ, 0 < n → Nat.Coprime n 2 → Polynomial.aeval ((1 / 3 : ℂ) ^ n) (exB t) ≠ 0) ↔ Even t) := by
  refine ⟨((candidate (1 / 3)).mpr rfl).2.2, ?_⟩
  simp only [ne_eq, exB_zero_iff, Nat.coprime_two_right]
  constructor
  · intro h
    by_contra hc
    have hodd := Nat.not_even_iff_odd.mp hc
    exact h t hodd.pos hodd rfl
  · rintro h n _ hodd rfl
    exact (Nat.not_even_iff_odd.mpr hodd) h

/-! ### Extra letters -/

section Extra
variable {K : Type} [Field K] [CharZero K]

/-- The letter `5` is a vertex when it is an extra letter with weight `3` and no other letter is divisible by `5`. The
functional is the `5`-adic valuation. -/
theorem vertex_five {A B : Polynomial ℚ} (hA : good 3 A) (hB : good 3 B) {extra : Finset ℕ}
    {P : ℕ → Polynomial ℚ} (hP : ExtraOk 3 2 extra P) (h5 : 5 ∈ extra) (one : P 5 = 1)
    (others : ∀ d ∈ extra, d ≠ 5 → ¬ 5 ∣ d) (x : K × K) :
    II106.vertex (openingData hA hB hP) () x 5 ∧
      II106.weight (openingData hA hB hP) () x 5 = Polynomial.C 3 := by
  have w : II106.weight (openingData hA hB hP) () x 5 = Polynomial.C 3 := by
    simp [weight, openingData, one, liftP]
  refine ⟨⟨?_, ?_, fun n => (n.factorization 5 : ℝ), ?_, ?_⟩, w⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h5)
  · rw [w]
    exact Polynomial.C_ne_zero.mpr (by norm_num)
  · intro a b ha hb
    change (((a * b).factorization 5 : ℕ) : ℝ) = ((a.factorization 5 : ℕ) : ℝ) + ((b.factorization 5 : ℕ) : ℝ)
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Nat.cast_add]
  · intro e he _ hne
    have h0 : e.factorization 5 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      · exact others e he hne
    have h1 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by norm_num)
    simp only [h0, h1]
    norm_num

/-- **Extra letters restore independence** (Section 6.3). With `A = (1-z)(1-3z)`, `B = 1 - 3^t z`, `t ≥ 1`, and extra letters
among which `5` has weight `3 · 1` and the others are not divisible by `5`, the family of all labelled argument and
parameter derivatives is independent at every point and for all permitted nodes.

Uses: OpenAI library (through Theorem A.1). -/
theorem extra_letters_independent [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ] {t : ℕ} (ht : 1 ≤ t)
    {extra : Finset ℕ} {P : ℕ → Polynomial ℚ} (hP : ExtraOk 3 2 extra P) (h5 : 5 ∈ extra) (one : P 5 = 1)
    (others : ∀ d ∈ extra, d ≠ 5 → ¬ 5 ∣ d) (j : K →+* PadicAlgCl 3)
    (N : Unit → Set (K × K)) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ _ : Block N, Unit → Germ K)
    (sol : ∀ b g, solves (openingData (q := 2) exA_good (exB_good t) hP) b.1 b.2.val g (F b g))
    (α : K) (hα : disk α) :
    AlgebraicIndependent K (fun z : Index 2 (fun _ : Unit => Unit) N =>
      iteratedDeriv z.val.2.2.2.1
        (Bridge.fn (hassePair z.val.2.2.2.2.1 z.val.2.2.2.2.2 (F z.val.1 z.val.2.1)))
        (algebraMap K ℂ α ^ z.val.2.2.1)) := by
  refine Bridge.main_ordinary (C := AlgebraicClosure (ZMod 3)) _ N j α (le_refl 2) (by norm_num)
    (openingData_tests (le_refl 2) (by norm_num) exA_good (exB_good t) hP exA_red (exB_red ht)) hα.1 hα.2
    nodes F sol ?_
  intro b i
  obtain ⟨hv, hw⟩ := vertex_five exA_good (exB_good t) hP h5 one others b.2.val
  refine ⟨5, hv, fun n _ _ => ?_⟩
  rw [hw, Polynomial.eval_C]
  norm_num

/-- The two cases of the article: `I = {5}`, `P_5 = 1`, that is, the further term `3 F(z^{10})`; and `I = {5,7}`, `P_5 = 1`,
`P_7 = 1 - 3z`, that is, `3 F(z^{10}) + 3 (1-3z) F(z^{14})`. -/
theorem extra_cases :
    (ExtraOk 3 2 {5} (fun _ => 1) ∧ ∀ d ∈ ({5} : Finset ℕ), d ≠ 5 → ¬ 5 ∣ d) ∧
    (ExtraOk 3 2 {5, 7} (fun d => if d = 5 then 1 else 1 - 3 * Polynomial.X) ∧
      ∀ d ∈ ({5, 7} : Finset ℕ), d ≠ 5 → ¬ 5 ∣ d) := by
  have g7 : good 3 (1 - 3 * Polynomial.X : Polynomial ℚ) := by
    have h : (1 - 3 * Polynomial.X : Polynomial ℚ) = liftInt (1 - 3 * Polynomial.X) := by simp [liftInt]
    exact h ▸ II177.integral 3 _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_singleton] at hd
    subst hd
    exact ⟨by norm_num, by norm_num, good_one⟩
  · intro d hd h
    exact absurd (Finset.mem_singleton.mp hd) h
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨by norm_num, by norm_num, good_one⟩
    · rw [Finset.mem_singleton] at hd
      subst hd
      exact ⟨by norm_num, by norm_num, g7⟩
  · intro d hd h
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact absurd rfl h
    · rw [Finset.mem_singleton] at hd
      subst hd
      norm_num

end Extra

/-! ### Relations -/

/-- A nontrivial affine relation with coefficients in `k` contradicts algebraic independence over `k`. -/
theorem not_independent_of_relation {k E ι : Type} [Field k] [Field E] [Algebra k E] {v : ι → E}
    (s : Finset ι) (c : ι → k) (c0 : k)
    (rel : ∑ i ∈ s, algebraMap k E (c i) * v i = algebraMap k E c0) {i0 : ι} (h0 : i0 ∈ s) (hc : c i0 ≠ 0) :
    ¬ AlgebraicIndependent k v := by
  classical
  intro ai
  let u : ι →₀ k := Finsupp.onFinset s (fun i => if i ∈ s then c i else 0)
    (fun i h => by by_contra h'; exact h (ite_eq_right h'))
  have hu (i : ι) (hi : i ∈ s) : u i = c i := ite_eq_left hi
  have h := affine_relation_trivial ai u c0 (by
    rw [← rel, Finset.sum_subset (Finsupp.support_onFinset_subset : u.support ⊆ s)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_mul])]
    exact Finset.sum_congr rfl (fun i hi => by rw [hu i hi]))
  exact hc (by rw [← hu i0 h0, h, Finsupp.zero_apply])

/-- **A list and its dilation** (end of Section 5.4). Let `U` be the holomorphic solution on the disc of
`U(z) = z/(1-z) + (1-z) U(z²) + U(z⁶)`, `U(0) = 0`, and `α` algebraic, `0 < |α| < 1`. The values `U(α^n)`, `n` odd, are
algebraically independent; so are the values `(V_2 U)(α^n) = U(α^{2n})`, `n` odd; the two families together are
algebraically dependent, because `U(α)`, `U(α²)` and `U(α⁶)` are related by the equation.

Uses: OpenAI library (through Theorem A.1), only for the two independence assertions. -/
theorem union_dependent {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (Metric.ball 0 1)) (h0 : U 0 = 0)
    (he : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6))
    {α : ℂ} (alg : IsAlgebraic ℚ α) (hα : α ≠ 0) (hz : ‖α‖ < 1) :
    AlgebraicIndependent Qbar (fun n : {n : ℕ // Odd n} => U (α ^ n.val)) ∧
    AlgebraicIndependent Qbar (fun n : {n : ℕ // Odd n} => U ((α ^ n.val) ^ 2)) ∧
    ¬ AlgebraicIndependent Qbar (Sum.elim (fun n : {n : ℕ // Odd n} => U (α ^ n.val))
      (fun n : {n : ℕ // Odd n} => U ((α ^ n.val) ^ 2))) := by
  have zeroth {β : ℂ} (alg : IsAlgebraic ℚ β) (hβ : β ≠ 0) (hz : ‖β‖ < 1) :
      AlgebraicIndependent Qbar (fun n : {n : ℕ // Odd n} => U (β ^ n.val)) := by
    have h := (Bridge.abstract_holomorphic hU h0 he alg hβ hz).comp
      (fun n : {n : ℕ // Odd n} => ((n, 0) : {n : ℕ // Odd n} × ℕ)) (fun a b hab => congrArg Prod.fst hab)
    simpa [Function.comp_def] using h
  refine ⟨zeroth alg hα hz, ?_, ?_⟩
  · have h := zeroth (alg.pow 2) (pow_ne_zero 2 hα) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
    simpa only [← pow_mul, mul_comm] using h
  · classical
    let a : Qbar := ⟨α, mem_algebraicClosure_iff.mpr alg⟩
    let o1 : {n : ℕ // Odd n} := ⟨1, odd_one⟩
    let o3 : {n : ℕ // Odd n} := ⟨3, by decide⟩
    have ne13 : (Sum.inr o1 : {n : ℕ // Odd n} ⊕ {n : ℕ // Odd n}) ≠ Sum.inr o3 := by
      simp [o1, o3]
    refine not_independent_of_relation {Sum.inl o1, Sum.inr o1, Sum.inr o3}
      (fun i => if i = Sum.inl o1 then 1 else if i = Sum.inr o1 then -(1 - a) else -1) (a / (1 - a)) ?_
      (Finset.mem_insert_self _ _) (by simp)
    rw [Finset.sum_insert (by simp), Finset.sum_pair ne13]
    have e1 := he α hz
    have hs : algebraMap Qbar ℂ a = α := rfl
    simp only [ite_true, reduceCtorEq, ite_false, ne13.symm, Sum.elim_inl, Sum.elim_inr, map_neg, map_sub, map_one,
      map_div₀, hs, o1, o3, pow_one, ← pow_mul]
    norm_num
    rw [e1]
    ring

end CandidateII.Zeros
