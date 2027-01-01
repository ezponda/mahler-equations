import CandidateII.Zeros.Opening
import CandidateII.Zeros.Setting

/-!
# Corollary 6.4 with its finite stopping rule (Article II, label `profiles:test`)

The test asks for a pair `A(β) = B(β^{ℓ^k}) = 0` with `0 < |β| < 1` and `k ≥ 0`. For a zero `β` of `A` one
iterates `|β|^{ℓ^k}` until it falls below the least modulus of a nonzero root of `B` in the disc.

* `discRoots P`: the finite set of roots of `P` in `0 < |z| < 1`.
* `leastModulus B`: the least modulus of an element of `discRoots B` (`1` if there is none).
* `cutoff ℓ ρ r = ⌊log_ℓ ⌊log ρ / log r⌋⌋`: an explicit bound. `le_cutoff`: if `ρ ≤ r^{ℓ^k}` then
  `k ≤ cutoff ℓ ρ r`; `le_cutoff_iff` is the equivalence when `ρ ≤ r`.
* `forbiddenPair_iff`: a forbidden pair exists exactly when there is one with `β ∈ discRoots A`,
  `leastModulus B ≤ |β|^{ℓ^k}` and `k ≤ cutoff ℓ (leastModulus B) |β|`.
* `pairsToTest_finite`: the set of pairs `(β,k)` that the printed rule examines is finite.
* `coefficient_bound`: a lower bound for the nonzero roots of `B` in the disc in terms of its coefficients.
* `corollary_6_4`: the corollary with this rule.
* `zero_test_finite`: the test of page 2 with this rule.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open Polynomial II195 II222 II228
open II106 (good red)

section Rule
variable {K : Type} [Field K] [Algebra K ℂ]

open scoped Classical in
/-- The roots of `P` in the punctured open unit disc. -/
def discRoots (P : K[X]) : Finset K := P.roots.toFinset.filter disk

theorem disk_of_mem {P : K[X]} {z : K} (hz : z ∈ discRoots P) : disk z := by
  simp only [discRoots, Finset.mem_filter] at hz
  exact hz.2

theorem mem_discRoots {P : K[X]} (hP : P ≠ 0) (z : K) : z ∈ discRoots P ↔ disk z ∧ P.eval z = 0 := by
  classical
  simp only [discRoots, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
  tauto

open scoped Classical in
/-- The least modulus of a root of `B` in `0 < |z| < 1`, and `1` if there is no such root. -/
def leastModulus (B : K[X]) : ℝ :=
  if h : (discRoots B).Nonempty then (discRoots B).inf' h (fun z => ‖algebraMap K ℂ z‖) else 1

theorem leastModulus_le {B : K[X]} {z : K} (hz : z ∈ discRoots B) :
    leastModulus B ≤ ‖algebraMap K ℂ z‖ := by
  rw [leastModulus, dite_eq_left ⟨z, hz⟩]
  exact Finset.inf'_le _ hz

/-- The least modulus is attained when `B` has a root in the punctured disc. -/
theorem leastModulus_attained {B : K[X]} (h : (discRoots B).Nonempty) :
    ∃ z ∈ discRoots B, leastModulus B = ‖algebraMap K ℂ z‖ := by
  rw [leastModulus, dite_eq_left h]
  exact Finset.exists_mem_eq_inf' h (fun z => ‖algebraMap K ℂ z‖)

theorem leastModulus_pos (B : K[X]) : 0 < leastModulus B := by
  by_cases h : (discRoots B).Nonempty
  · obtain ⟨z, hz, e⟩ := leastModulus_attained h
    rw [e]
    exact (disk_of_mem hz).1
  · rw [leastModulus, dite_eq_right h]
    exact one_pos

end Rule

/-- The explicit bound for the exponent `k`: the integer part of `log_ℓ (log ρ / log r)`. -/
def cutoff (ℓ : ℕ) (ρ r : ℝ) : ℕ := Nat.log ℓ ⌊Real.log ρ / Real.log r⌋₊

section Cutoff
variable {ℓ : ℕ} {ρ r : ℝ}

theorem le_pow_iff (hρ : 0 < ρ) (h0 : 0 < r) (h1 : r < 1) {m : ℕ} (hm : m ≠ 0) :
    ρ ≤ r ^ m ↔ m ≤ ⌊Real.log ρ / Real.log r⌋₊ := by
  rw [← Real.log_le_log_iff hρ (pow_pos h0 m), Real.log_pow, Nat.le_floor_iff' hm,
    le_div_iff_of_neg (Real.log_neg h0 h1)]

/-- The explicit bound: if `ρ ≤ r^{ℓ^k}` then `k ≤ ⌊log_ℓ (log ρ / log r)⌋`. -/
theorem le_cutoff (hℓ : 1 < ℓ) (hρ : 0 < ρ) (h0 : 0 < r) (h1 : r < 1) {k : ℕ} (h : ρ ≤ r ^ ℓ ^ k) :
    k ≤ cutoff ℓ ρ r :=
  Nat.le_log_of_pow_le hℓ ((le_pow_iff hρ h0 h1 (pow_ne_zero k (by omega))).mp h)

/-- The bound is exact: when `ρ ≤ r`, the exponents `k` with `ρ ≤ r^{ℓ^k}` are those with `k ≤ cutoff ℓ ρ r`. -/
theorem le_cutoff_iff (hℓ : 1 < ℓ) (hρ : 0 < ρ) (h1 : r < 1) (hr : ρ ≤ r) {k : ℕ} :
    ρ ≤ r ^ ℓ ^ k ↔ k ≤ cutoff ℓ ρ r := by
  have h0 := hρ.trans_le hr
  refine ⟨le_cutoff hℓ hρ h0 h1, fun h => (le_pow_iff hρ h0 h1 (pow_ne_zero k (by omega))).mpr ?_⟩
  have one : 1 ≤ ⌊Real.log ρ / Real.log r⌋₊ :=
    (le_pow_iff hρ h0 h1 one_ne_zero).mp (by rwa [pow_one])
  exact Nat.pow_le_of_le_log (by omega) h

end Cutoff

section Pairs
variable {K : Type} [Field K] [Algebra K ℂ]

/-- A forbidden pair of Corollary 6.4: `A(β) = B(β^{ℓ^k}) = 0` with `0 < |β| < 1` and `k ≥ 0`. -/
def ForbiddenPair (ℓ : ℕ) (A B : K[X]) (β : K) (k : ℕ) : Prop :=
  disk β ∧ A.eval β = 0 ∧ B.eval (β ^ ℓ ^ k) = 0

/-- **The stopping rule.** In a forbidden pair `|β|^{ℓ^k}` is at least the least modulus of a root of `B` in the
punctured disc; hence `k ≤ ⌊log_ℓ (log ρ / log |β|)⌋`, `ρ = leastModulus B`. -/
theorem ForbiddenPair.bound {ℓ : ℕ} (hℓ : 1 < ℓ) {A B : K[X]} (hB : B ≠ 0) {β : K} {k : ℕ}
    (h : ForbiddenPair ℓ A B β k) :
    leastModulus B ≤ ‖algebraMap K ℂ β‖ ^ ℓ ^ k ∧ k ≤ cutoff ℓ (leastModulus B) ‖algebraMap K ℂ β‖ := by
  have hb : disk (β ^ ℓ ^ k) := disk_pow h.1 _ (pow_pos (by omega) k)
  have h1 := leastModulus_le ((mem_discRoots hB _).mpr ⟨hb, h.2.2⟩)
  rw [map_pow, norm_pow] at h1
  exact ⟨h1, le_cutoff hℓ (leastModulus_pos B) h.1.1 h.1.2 h1⟩

/-- **The test is finite**: it suffices to examine the finitely many `β` in `discRoots A` and, for each one, the
exponents `k ≤ cutoff ℓ (leastModulus B) |β|`. -/
theorem forbiddenPair_iff {ℓ : ℕ} (hℓ : 1 < ℓ) {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    (∃ β k, ForbiddenPair ℓ A B β k) ↔
      ∃ β ∈ discRoots A, ∃ k ∈ Finset.range (cutoff ℓ (leastModulus B) ‖algebraMap K ℂ β‖ + 1),
        B.eval (β ^ ℓ ^ k) = 0 := by
  constructor
  · rintro ⟨β, k, h⟩
    exact ⟨β, (mem_discRoots hA β).mpr ⟨h.1, h.2.1⟩, k,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h.bound hℓ hB).2), h.2.2⟩
  · rintro ⟨β, hβ, k, -, hk⟩
    exact ⟨β, k, ((mem_discRoots hA β).mp hβ).1, ((mem_discRoots hA β).mp hβ).2, hk⟩

/-- The pairs that the printed rule examines: `β` a root of `A` in `0 < |z| < 1` and `k ≥ 0` such that `|β|^{ℓ^k}` has not
fallen below the least modulus of a root of `B` in `0 < |z| < 1`. -/
def pairsToTest (ℓ : ℕ) (A B : K[X]) : Set (K × ℕ) :=
  {p | p.1 ∈ discRoots A ∧ leastModulus B ≤ ‖algebraMap K ℂ p.1‖ ^ ℓ ^ p.2}

/-- **The set of pairs to test is finite**, and it contains every forbidden pair when `AB ≠ 0`. -/
theorem pairsToTest_finite {ℓ : ℕ} (hℓ : 1 < ℓ) (A B : K[X]) :
    (pairsToTest ℓ A B).Finite ∧
      (A ≠ 0 → B ≠ 0 → ∀ β k, ForbiddenPair ℓ A B β k → (β, k) ∈ pairsToTest ℓ A B) := by
  classical
  refine ⟨((discRoots A).biUnion (fun β => (Finset.range
    (cutoff ℓ (leastModulus B) ‖algebraMap K ℂ β‖ + 1)).image (fun k => (β, k)))).finite_toSet.subset ?_,
    fun hA hB β k h => ⟨(mem_discRoots hA β).mpr ⟨h.1, h.2.1⟩, (h.bound hℓ hB).1⟩⟩
  rintro ⟨β, k⟩ ⟨h1, h2⟩
  have hβ : disk β := disk_of_mem h1
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨β, h1, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_cutoff hℓ (leastModulus_pos B) hβ.1 hβ.2 h2)), rfl⟩⟩)

/-- A bound that uses only the coefficients of `B`: a root `z ≠ 0`, `|z| ≤ 1`, satisfies
`|b_t| ≤ |z| ∑_{i > t} |b_i|`, where `b_t` is the lowest nonzero coefficient of `B`. -/
theorem coefficient_bound {B : K[X]} (hB : B ≠ 0) {z : K} (h0 : z ≠ 0)
    (h1 : ‖algebraMap K ℂ z‖ ≤ 1) (hz : B.eval z = 0) :
    ‖algebraMap K ℂ B.trailingCoeff‖ ≤
      ‖algebraMap K ℂ z‖ * ∑ i ∈ B.support.erase B.natTrailingDegree, ‖algebraMap K ℂ (B.coeff i)‖ := by
  set t := B.natTrailingDegree with ht
  have ne : algebraMap K ℂ z ≠ 0 := (_root_.map_ne_zero _).mpr h0
  have hsum : ∑ i ∈ B.support, algebraMap K ℂ (B.coeff i) * algebraMap K ℂ z ^ i = 0 := by
    have h := congrArg (algebraMap K ℂ) hz
    rw [eval_eq_sum, Polynomial.sum, map_sum, map_zero] at h
    simpa only [map_mul, map_pow] using h
  rw [← Finset.add_sum_erase _ _ (natTrailingDegree_mem_support_of_nonzero hB)] at hsum
  have h2 : ‖algebraMap K ℂ (B.coeff t)‖ * ‖algebraMap K ℂ z‖ ^ t ≤
      (‖algebraMap K ℂ z‖ * ∑ i ∈ B.support.erase t, ‖algebraMap K ℂ (B.coeff i)‖) *
        ‖algebraMap K ℂ z‖ ^ t := by
    rw [← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_left hsum, norm_neg, mul_right_comm, ← norm_mul,
      ← pow_succ', Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) h1 ?_) (norm_nonneg _)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne
      (natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi).symm)
  exact le_of_mul_le_mul_right h2 (pow_pos (norm_pos_iff.mpr ne) t)

end Pairs

section Corollary
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q M ℓ : ℕ}

/-- **Corollary 6.4** (a test on two zero sets), with an explicit stopping rule.

In the setting of Section 6 (`Equation`, deep independence for all orders) let `𝒜 = {1,ℓ} ∪ I`, `ℓ` a prime not
dividing `q`, each `d ∈ I` greater than one and prime to `qℓ`, `A = a_1`, `B = a_ℓ`, `AB ≠ 0`.

* `independence`: if there is no forbidden pair, the family of all labelled argument derivatives is independent
  at every point;
* `necessity`: when `I` is empty, a forbidden pair `(β,k)` gives a dependence at the point `β`, so the condition is
  also necessary;
* `finite`: a forbidden pair exists exactly when one is found among the roots `β` of `A` in the punctured disc and the
  exponents `k ≤ ⌊log_ℓ (log ρ / log |β|)⌋`, `ρ` the least modulus of a root of `B` in the punctured disc;
* `empty`: if `A` or `B` has no zero in the punctured disc, there is no forbidden pair.

Difference: none in the assertion; the printed rule "iterate until the modulus falls below that of every nonzero
root of `B`" is given with the explicit exponent. -/
structure Corollary64 (e : Equation K q 1 M) (ℓ : ℕ) (I : Finset ℕ) : Prop where
  independence : (¬ ∃ β k, ForbiddenPair ℓ (e.a.A 1) (e.a.A ℓ) β k) → ∀ x : K, disk x →
    AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ z.1.val) z.2)
  necessity : I = ∅ → ∀ β k, ForbiddenPair ℓ (e.a.A 1) (e.a.A ℓ) β k →
    ¬ AlgebraicIndependent K (fun z : Obs q => jets e.f (β ^ z.1.val) z.2)
  finite : (∃ β k, ForbiddenPair ℓ (e.a.A 1) (e.a.A ℓ) β k) ↔
    ∃ β ∈ discRoots (e.a.A 1),
      ∃ k ∈ Finset.range (cutoff ℓ (leastModulus (e.a.A ℓ)) ‖algebraMap K ℂ β‖ + 1),
        (e.a.A ℓ).eval (β ^ ℓ ^ k) = 0
  empty : (∀ z : K, disk z → (e.a.A 1).eval z ≠ 0) ∨ (∀ z : K, disk z → (e.a.A ℓ).eval z ≠ 0) →
    ¬ ∃ β k, ForbiddenPair ℓ (e.a.A 1) (e.a.A ℓ) β k

/-- Corollary 6.4: see `Corollary64`. -/
theorem corollary_6_4 (e : Equation K q 1 M) (deep : DeepJets e) (hℓ : ℓ.Prime) (hqℓ : ¬ ℓ ∣ q)
    {I : Finset ℕ} (hI : ∀ d ∈ I, 1 < d ∧ d.Coprime (q * ℓ)) (hS : e.a.S = {1, ℓ} ∪ I)
    (hB : e.a.A ℓ ≠ 0) : Corollary64 e ℓ I := by
  have cop : ℓ.Coprime q := hℓ.coprime_iff_not_dvd.mpr hqℓ
  let a : Lab q := letterOne q
  let b : Lab q := ⟨ℓ, hℓ.pos, cop⟩
  let t := e.system deep
  have mem (d : Lab q) : d ∈ t.S ↔ d.val = 1 ∨ d.val = ℓ ∨ d.val ∈ I := by
    rw [e.mem_system deep, hS]
    simp
  refine ⟨fun none x hx => ?_, fun hIe β k h => ?_, forbiddenPair_iff hℓ.one_lt e.lo_ne hB, ?_⟩
  · refine II222.sufficient t a b rfl hℓ ((mem a).mpr (Or.inl rfl)) ((mem b).mpr (Or.inr (Or.inl rfl))) ?_
      (fun β hβ k h1 h2 => none ⟨β, k, hβ, h1, h2⟩) x hx
    intro d hd h1 h2 hdiv
    rcases (mem d).mp hd with h | h | h
    · exact h1 (Subtype.ext h)
    · exact h2 (Subtype.ext h)
    · have hc : Nat.Coprime d.val ℓ := (Nat.coprime_mul_iff_right.mp (hI _ h).2).2
      exact hℓ.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hdiv dvd_rfl))
  · refine II222.necessary t a b rfl hℓ ?_ β h.1 k h.2.1 h.2.2
    ext d
    rw [mem, hIe]
    simp only [Finset.notMem_empty, or_false, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    rfl
  · rintro h ⟨β, k, hβ, h1, h2⟩
    rcases h with h | h
    · exact h β hβ h1
    · exact h _ (power hβ _ (pow_pos hℓ.pos k)) h2

end Corollary

section Opening
variable {q ℓ : ℕ}

/-- **The test of page 2 is finite.** For the equation of page 2, independence at every point is decided by the roots
`β` of `A` in `0 < |z| < 1` and, for each of them, the exponents `k ≤ ⌊log_ℓ (log ρ / log |β|)⌋`, `ρ` the least modulus
of a root of `B` in `0 < |z| < 1`.

Uses: OpenAI library (through Theorem A.1). -/
theorem zero_test_finite [Fact ℓ.Prime] (hq : 2 ≤ q) (hqℓ : ¬ ℓ ∣ q) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0) {F : ℂ → ℂ} (hF : IsSolution q ℓ A B F) :
    (∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 → AlgebraicIndependent Bridge.Qbar
      (fun u : ℕ × {n : ℕ // 0 < n ∧ Nat.Coprime n q} => eulerDeriv^[u.1] F (α ^ u.2.val))) ↔
    ∀ β ∈ discRoots (A.map (algebraMap ℚ ℂ)),
      ∀ k ∈ Finset.range (cutoff ℓ (leastModulus (B.map (algebraMap ℚ ℂ))) ‖β‖ + 1),
        Polynomial.aeval (β ^ ℓ ^ k) B ≠ 0 := by
  have hℓ : ℓ.Prime := Fact.out
  have red0 : red (ZMod ℓ) (0 : Polynomial ℚ) = 0 := by simp [red]
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [red0] at redA
    simpa using congrArg (Polynomial.eval 0) redA
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [red0] at redB
    simp at redB
  have inj := (algebraMap ℚ ℂ).injective
  have key := forbiddenPair_iff (K := ℂ) hℓ.one_lt ((Polynomial.map_ne_zero_iff inj).mpr hA0)
    ((Polynomial.map_ne_zero_iff inj).mpr hB0)
  simp only [ForbiddenPair, disk, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_map_algebraMap]
    at key
  rw [zero_test hq hqℓ hA hB redA redB hF]
  have e : (∃ (β : ℂ) (k : ℕ), 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ Polynomial.aeval β A = 0 ∧
      Polynomial.aeval (β ^ (ℓ ^ k)) B = 0) ↔ ∃ (β : ℂ) (k : ℕ), (0 < ‖β‖ ∧ ‖β‖ < 1) ∧
        Polynomial.aeval β A = 0 ∧ Polynomial.aeval (β ^ (ℓ ^ k)) B = 0 := by
    simp only [and_assoc]
  rw [e, key]
  push Not
  rfl

end Opening

end CandidateII.Zeros
