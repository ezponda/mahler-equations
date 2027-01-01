import CandidateII.Principal
import CandidateII.Zeros.MainSetting

/-!
# The remarks after the Main Theorem (Article II, Section 1.3, after `ext:class`)

The printed paragraph makes four statements. Each has its own section here.

(a) "For prime `q` the second assertion covers every positive label; for `q = 4`, say, the label `2` is not
covered." The second assertion is about the numbers `(θ^j F^{[r,s]})(α^{q^i n})` with `i ≥ 0`, `(n,q) = 1`.
`Covered q m` says that the label `m` has the form `q^i n`. `covered_iff_prime`: every positive label is covered
exactly when `q` is prime. `rank_at_every_label`: the second assertion for any finite list of positive labels.

(b) "With a single input and no further substitutions, taking `j = r = s = 0` gives independence of the values at
all labels prime to `q` under (1.3)." `values_of_one_input` states it for a holomorphic solution of the equation.

(c) "The letters `1` and `ℓ` are always vertices, since they minimize `log d` and maximize `ν_ℓ(d)`
respectively." `one_is_vertex`, `long_is_vertex`, `vertices_at_permitted_node`.

(d) "At a fixed node only finitely many levels `i` need to be checked, because the nonzero roots of the weights
have positive modulus. The vertex may change with the level and the node, but at a given level it must serve
every label `n`." `LevelCondition` is the condition at one level, with this order of quantifiers;
`finitely_many_levels` is the statement, `roots_bounded_below` and `no_zero_at_deep_levels` its reason, with an
explicit level.
-/

set_option autoImplicit false

open II105 II106 MvPolynomial
open scoped Matrix

noncomputable section
namespace CandidateII.Local

/-! ## (a) Labels covered by the rank assertion -/

section Labels

/-- The label `m` occurs in the second assertion of the Main Theorem: `m = q^i n` with `n ≥ 1`, `(n,q) = 1`. -/
def Covered (q m : ℕ) : Prop := ∃ i n : ℕ, 0 < n ∧ Nat.Coprime n q ∧ m = q ^ i * n

/-- For prime `q` every positive label is covered. -/
theorem covered_of_prime {q : ℕ} (hq : q.Prime) {m : ℕ} (hm : 0 < m) : Covered q m := by
  obtain ⟨i, n, hn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.ne_one
  refine ⟨i, n, Nat.pos_of_ne_zero ?_, ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm, e⟩
  rintro rfl
  exact hn (dvd_zero q)

/-- For `q ≥ 2` every positive label is covered exactly when `q` is prime. -/
theorem covered_iff_prime {q : ℕ} (hq : 2 ≤ q) : (∀ m, 0 < m → Covered q m) ↔ q.Prime := by
  refine ⟨fun h => ?_, fun h m hm => covered_of_prime h hm⟩
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨i, n, hn, hc, e⟩ := h q.minFac hp.pos
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, one_mul] at e
    exact absurd (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd (e ▸ dvd_rfl) (Nat.minFac_dvd q))) hp.ne_one
  · have d : q ∣ q.minFac := by
      conv_rhs => rw [e]
      exact (dvd_pow_self q hi.ne').mul_right n
    rwa [Nat.dvd_antisymm (Nat.minFac_dvd q) d] at hp

/-- For `q = 4` the label `2` is not covered. -/
theorem two_not_covered : ¬ Covered 4 2 := by
  rintro ⟨i, n, hn, hc, e⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, one_mul] at e
    subst e
    exact absurd hc (by decide)
  · have h1 : 4 ^ 1 ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 4 ^ i ≤ 4 ^ i * n := Nat.le_mul_of_pos_right _ hn
    omega

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {q ℓ : ℕ} {I : Type} {G : I → Type}

/-- The number `(θ^j F^{[r,s]}_{c,g;v,w})(α^m)` for any positive integer `m`, a sum of a series; `b` is the pair of
`c` and the node `(v,w)`. -/
def observation (N : I → Set (K × K)) (α : K) (F : ∀ b : Block N, G b.1 → Germ K) (b : Block N) (g : G b.1)
    (m j r s : ℕ) : ℂ :=
  ∑' k : ℕ, algebraMap K ℂ (PowerSeries.coeff k (theta^[j] (hassePair r s (F b g)))) *
    algebraMap K ℂ α ^ (m * k)

omit [CharZero K] in
/-- At a covered label `m = q^i n` the observation is the number `(θ^j F^{[r,s]})(α^{q^i n})` of the Main Theorem. -/
theorem observation_eq (N : I → Set (K × K)) (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    (b : Block N) (g : G b.1) {m i n : ℕ} (h : 0 < n ∧ Nat.Coprime n q) (e : m = q ^ i * n) (j r s : ℕ) :
    observation N α F b g m j r s = II106.valAt (q := q) N α F i ⟨⟨b, g, n, j, r, s⟩, h⟩ := by
  subst e
  rfl

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Fact ℓ.Prime] [∀ c, Nonempty (G c)]

/-- **Remark (a): for prime `q` the second assertion of the Main Theorem covers every positive label.** For any
finite list of numbers `u_k = (θ^j F^{[r,s]}_{c,g;v,w})(α^{n_k})` with arbitrary `n_k ≥ 1`, there are a level `H`,
finitely many observations `ξ` at `α^{q^H}` with labels prime to `q`, and `b`, `M` over `K` with `u = b + M ξ`,
`trdeg_K K(u) = rank M` and `I_K(u) = (λ(Y - b) : λM = 0)`.

Uses: OpenAI library (through Theorem A.1). -/
theorem rank_at_every_label (hq : q.Prime) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (jj : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖jj x.1‖ = 1 ∧ ‖jj x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    -- the finite list, with arbitrary positive labels `n k`
    (m : ℕ) (b : Fin m → Block N) (g : ∀ k, G (b k).1) (n : Fin m → ℕ) (hn : ∀ k, 0 < n k) (j r s : Fin m → ℕ) :
    ∃ (H d : ℕ) (e : Fin d ↪ Index q G N) (β : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
      (∀ a, ∃ k, (e a).val.1 = b k) ∧
      (∀ k, observation N α F (b k) (g k) (n k) (j k) (r k) (s k) =
        algebraMap K ℂ (β k) + ∑ a, algebraMap K ℂ (M k a) * II106.valAt N α F H (e a)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K
        (Set.range fun k => observation N α F (b k) (g k) (n k) (j k) (r k) (s k))) = M.rank ∧
      RingHom.ker (aeval (R := K) fun k => observation N α F (b k) (g k) (n k) (j k) (r k) (s k)) =
        Ideal.span {p | ∃ lam : Fin m → K, M.transpose *ᵥ lam = 0 ∧ p = ∑ k, C (lam k) * (X k - C (β k))} := by
  choose i n' hn' hc e using fun k => covered_of_prime hq (hn k)
  let z : Fin m → Index q G N := fun k => ⟨⟨b k, g k, n' k, j k, r k, s k⟩, hn' k, hc k⟩
  have same : (fun k => observation N α F (b k) (g k) (n k) (j k) (r k) (s k)) =
      fun k => II106.valAt N α F (i k) (z k) :=
    funext fun k => observation_eq N α F (b k) (g k) ⟨hn' k, hc k⟩ (e k) (j k) (r k) (s k)
  obtain ⟨⟨H, hH⟩, rest⟩ := Principal.main_theorem_rank hq.two_le hqℓ t residual jj N permitted F eqF α hα0 hα1
    m z i
  obtain ⟨d, e', β, M, h1, -, h3, h4, h5⟩ := rest H hH
  refine ⟨H, d, e', β, M, h1, fun k => (congrFun same k).trans (h3 k), ?_, ?_⟩
  · rw [same]
    exact h4
  · rw [same]
    exact h5

end Labels

/-! ## (c) The letters `1` and `ℓ` are vertices -/

section Vertices
variable {K : Type} [Field K] [CharZero K] {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}
  (t : Data ℓ q I G) (c : I) (x : K × K)

omit [CharZero K] in
/-- A letter other than `1` is greater than `1`. -/
theorem one_lt_letter {d : ℕ} (hd : d ∈ alphabet t c) (h1 : d ≠ 1) : 1 < d := by
  rcases Finset.mem_insert.mp hd with h | h
  · exact absurd h h1
  rcases Finset.mem_insert.mp h with h | h
  · exact h ▸ (Fact.out : ℓ.Prime).one_lt
  · exact ((t.ok c).2.2.2.1 d h).1

omit [CharZero K] in
/-- A letter other than `ℓ` is prime to `ℓ`. -/
theorem not_dvd_letter {d : ℕ} (hd : d ∈ alphabet t c) (h1 : d ≠ ℓ) : ¬ ℓ ∣ d := by
  have hℓ : ℓ.Prime := Fact.out
  rcases Finset.mem_insert.mp hd with h | h
  · rw [h]
    exact hℓ.one_lt.not_ge ∘ Nat.le_of_dvd one_pos
  rcases Finset.mem_insert.mp h with h | h
  · exact absurd h h1
  · intro hdiv
    have hc : Nat.Coprime d ℓ := (Nat.coprime_mul_iff_right.mp ((t.ok c).2.2.2.1 d h).2.1).2
    exact hℓ.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hdiv dvd_rfl))

/-- **Remark (c), first half.** If `1` is a letter (its weight at the node is not zero), it is a vertex: `-log d` is
additive in the exponent vector and is greatest at `d = 1`. -/
theorem one_is_vertex (h : weight t c x 1 ≠ 0) : vertex t c x 1 := by
  refine ⟨Finset.mem_insert_self _ _, h, fun n => -Real.log n, fun a b ha hb => ?_, fun e he _ hne => ?_⟩
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    simp only [Nat.cast_mul, Real.log_mul ha' hb', neg_add]
  · simp only [Nat.cast_one, Real.log_one, neg_zero, neg_lt_zero]
    exact Real.log_pos (by exact_mod_cast one_lt_letter t c he hne)

/-- **Remark (c), second half.** If `ℓ` is a letter, it is a vertex: the exponent `ν_ℓ(d)` is `1` at `d = ℓ` and
`0` at every other letter. -/
theorem long_is_vertex (h : weight t c x ℓ ≠ 0) : vertex t c x ℓ := by
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h, fun n => (padicValNat ℓ n : ℝ),
    fun a b ha hb => ?_, fun e he _ hne => ?_⟩
  · simp only [padicValNat.mul ha.ne' hb.ne', Nat.cast_add]
  · simp only [padicValNat.eq_zero_of_not_dvd (not_dvd_letter t c he hne),
      padicValNat_self, Nat.cast_zero, Nat.cast_one]
    exact one_pos

/-- **Remark (c), at the nodes of the Main Theorem.** Under the standing condition of Section 1.2 and at every
permitted node the weights of `1` and `ℓ` are not zero, so both are letters and both are vertices. -/
theorem vertices_at_permitted_node (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) : vertex t c x 1 ∧ vertex t c x ℓ :=
  ⟨one_is_vertex t c x (Zeros.weight_one_ne_zero t residual j c x permitted),
    long_is_vertex t c x (Zeros.weight_long_ne_zero t residual j c x permitted)⟩

end Vertices

/-! ## (d) Finitely many levels -/

section LevelsToCheck
variable {K : Type} [Field K] [CharZero K] {q ℓ : ℕ} {I : Type} {G : I → Type}
  (t : Data ℓ q I G) (c : I) (x : K × K) (α : K)

/-- The condition (1.3) at one level `i`: one vertex `d`, which may depend on the level and on the node, serves
every label `n`. -/
def LevelCondition (i : ℕ) : Prop :=
  ∃ d, vertex t c x d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q → (weight t c x d).eval (α ^ (q ^ i * n)) ≠ 0

/-- The pivot condition (1.3) at `α^{q^H}` is the conjunction of the conditions at the levels `H + i`. -/
theorem pivot_iff_levels (N : I → Set (K × K)) (H : ℕ) (b : Block N) :
    pivot t N α H b ↔ ∀ i, LevelCondition t b.1 b.2.val α (H + i) := Iff.rfl

variable [Algebra K ℂ]

/-- The nonzero roots of the weights at a node have moduli bounded below by some `ρ > 0`. -/
theorem roots_bounded_below : ∃ ρ : ℝ, 0 < ρ ∧ ∀ d ∈ alphabet t c, weight t c x d ≠ 0 →
    ∀ y : K, y ≠ 0 → (weight t c x d).eval y = 0 → ρ ≤ ‖algebraMap K ℂ y‖ := by
  classical
  let S : Finset K := (alphabet t c).biUnion fun d => (weight t c x d).roots.toFinset
  have ev : ∀ᶠ ρ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ S, y ≠ 0 → ρ ≤ ‖algebraMap K ℂ y‖ := by
    refine (Filter.eventually_all_finset S).mpr fun y _ => ?_
    by_cases hy : y = 0
    · exact Filter.Eventually.of_forall fun ρ h => absurd hy h
    · have h : 0 < ‖algebraMap K ℂ y‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr hy)
      exact ((eventually_le_nhds h).filter_mono nhdsWithin_le_nhds).mono fun ρ hρ _ => hρ
  obtain ⟨ρ, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨ρ, h2, fun d hd h0 y hy hr => h1 y ?_ hy⟩
  exact Finset.mem_biUnion.mpr ⟨d, hd, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h0).mpr hr)⟩

variable {t c x α}

/-- The reason in (d), with an explicit level: if `|y| ≥ ρ` for every nonzero root `y` of a weight and
`|α|^{q^{i₀}} < ρ`, then at every level `i ≥ i₀` no weight vanishes at any `α^{q^i n}`, `n ≥ 1`. -/
theorem no_zero_at_deep_levels (hq : 0 < q) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    {ρ : ℝ} (hρ : ∀ d ∈ alphabet t c, weight t c x d ≠ 0 →
      ∀ y : K, y ≠ 0 → (weight t c x d).eval y = 0 → ρ ≤ ‖algebraMap K ℂ y‖)
    {i₀ : ℕ} (hi₀ : ‖algebraMap K ℂ α‖ ^ q ^ i₀ < ρ) {i : ℕ} (hi : i₀ ≤ i) {d : ℕ} (hd : d ∈ alphabet t c)
    (h0 : weight t c x d ≠ 0) {n : ℕ} (hn : 0 < n) : (weight t c x d).eval (α ^ (q ^ i * n)) ≠ 0 := by
  intro hz
  have ne : α ≠ 0 := by
    rintro rfl
    simp at hα0
  have h1 := hρ d hd h0 _ (pow_ne_zero _ ne) hz
  rw [map_pow, norm_pow] at h1
  have h2 : ‖algebraMap K ℂ α‖ ^ (q ^ i * n) ≤ ‖algebraMap K ℂ α‖ ^ q ^ i₀ :=
    pow_le_pow_of_le_one hα0.le hα1.le
      ((Nat.pow_le_pow_right hq hi).trans (Nat.le_mul_of_pos_right _ hn))
  exact absurd (h1.trans_lt (h2.trans_lt hi₀)) (lt_irrefl _)

/-- **Remark (d).** At a fixed node only finitely many levels need to be checked: there is `i₀` such that no
weight vanishes at any `α^{q^i n}` with `i ≥ i₀`, `n ≥ 1`; consequently the condition (1.3) for this node holds if
and only if it holds at the levels `i < i₀`. The hypothesis is that `1` is a letter; it holds under the hypotheses
of the Main Theorem at every permitted node (`finitely_many_levels_permitted`). -/
theorem finitely_many_levels [Fact ℓ.Prime] (hq : 2 ≤ q) (hα0 : 0 < ‖algebraMap K ℂ α‖)
    (hα1 : ‖algebraMap K ℂ α‖ < 1) (one : weight t c x 1 ≠ 0) :
    ∃ i₀ : ℕ, (∀ i, i₀ ≤ i → ∀ d ∈ alphabet t c, weight t c x d ≠ 0 → ∀ n : ℕ, 0 < n →
        (weight t c x d).eval (α ^ (q ^ i * n)) ≠ 0) ∧
      ((∀ i, LevelCondition t c x α i) ↔ ∀ i < i₀, LevelCondition t c x α i) := by
  obtain ⟨ρ, hρ0, hρ⟩ := roots_bounded_below t c x
  have h1 : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).comp h1
  obtain ⟨i₀, hi₀⟩ := (h2.eventually (eventually_lt_nhds hρ0)).exists
  have deep : ∀ i, i₀ ≤ i → ∀ d ∈ alphabet t c, weight t c x d ≠ 0 → ∀ n : ℕ, 0 < n →
      (weight t c x d).eval (α ^ (q ^ i * n)) ≠ 0 := fun i hi d hd h0 n hn =>
    no_zero_at_deep_levels (by omega) hα0 hα1 hρ hi₀ hi hd h0 hn
  refine ⟨i₀, deep, fun h i _ => h i, fun h i => ?_⟩
  rcases lt_or_ge i i₀ with hi | hi
  · exact h i hi
  · exact ⟨1, one_is_vertex t c x one, fun n hn _ => deep i hi 1 (Finset.mem_insert_self _ _) one n hn⟩

/-- Remark (d) under the hypotheses of the Main Theorem, for a permitted node. -/
theorem finitely_many_levels_permitted [Fact ℓ.Prime] (hq : 2 ≤ q)
    (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1) :
    ∃ i₀ : ℕ, (∀ i, i₀ ≤ i → ∀ d ∈ alphabet t c, weight t c x d ≠ 0 → ∀ n : ℕ, 0 < n →
        (weight t c x d).eval (α ^ (q ^ i * n)) ≠ 0) ∧
      ((∀ i, LevelCondition t c x α i) ↔ ∀ i < i₀, LevelCondition t c x α i) :=
  finitely_many_levels hq hα0 hα1 (Zeros.weight_one_ne_zero t residual j c x permitted)

end LevelsToCheck

end CandidateII.Local
