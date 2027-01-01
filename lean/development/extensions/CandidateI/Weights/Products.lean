import CandidateI.Weights.Cells
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Corollary 16.10 (`valrotations`): Fourier inversion and product cells

`S` is a finite set of primes, `L, M ≥ 1`, every prime divisor of `L` is in `S`. Everything is a
function on the positive integers with values in a field `F` of characteristic zero.

* `rot F S β m ζ n = 1_{m ∣ n} ζ^(n/m) ∏_p (ν_p(n) - ν_p(m))^{β_p}`: the coefficients of
  `Φ_β(ζ z^m)`.
* `wt F S M β m r`: the printed weight `w_{β,m,r}`.
* `rot_eq_sum`, `wt_eq_sum`: Fourier inversion over the `M`-th roots of unity.
* `wt_eq_prod`: `w_{β,m,r}` is a product of local conditions at the primes of `S` and of one
  congruence modulo `M_0`.
* `bas F S L M κ γ s`: the function `1_Γ y^γ` for the product cell `Γ` with cells `κ_p` and residue `s`
  modulo `M_0`.
* `bas_mem_span`: `1_Γ y^γ` is a combination of the functions `rot F S γ m ζ`.
* `rot_mem_span`: `rot F S β m ζ` is a combination of functions `1_Γ y^γ` with `γ ≤ β`.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI

variable {S : Alphabet}

/-! ### Arithmetic of `L` and `M` -/

/-- `M_0 = M / ∏_{p ∈ S} p^{ν_p(M)}`. -/
def rest (S : Alphabet) (M : ℕ) : ℕ := M / ∏ p ∈ S, p ^ M.factorization p

theorem fac_prod (hS : PrimeSet S) (f : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ f p).factorization q = if q ∈ S then f q else 0 := by
  rw [Nat.factorization_prod fun p hp => (pow_pos (hS p hp).pos _).ne', Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun p hp => show (p ^ f p).factorization q = if p = q then f p else 0 by
    rw [(hS p hp).factorization_pow, Finsupp.single_apply]]
  rw [Finset.sum_ite_eq' S q f]

theorem prod_pow_pos (hS : PrimeSet S) (f : ℕ → ℕ) : 0 < ∏ p ∈ S, p ^ f p :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

theorem prod_pow_dvd (hS : PrimeSet S) {M : ℕ} (hM : M ≠ 0) :
    ∏ p ∈ S, p ^ M.factorization p ∣ M := by
  rw [← Nat.factorization_le_iff_dvd (prod_pow_pos hS _).ne' hM]
  intro q
  rw [fac_prod hS]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem rest_mul (hS : PrimeSet S) {M : ℕ} (hM : M ≠ 0) :
    rest S M * ∏ p ∈ S, p ^ M.factorization p = M :=
  Nat.div_mul_cancel (prod_pow_dvd hS hM)

theorem rest_pos (hS : PrimeSet S) {M : ℕ} (hM : M ≠ 0) : 0 < rest S M :=
  Nat.pos_of_ne_zero fun h => hM (by rw [← rest_mul hS hM, h, zero_mul])

theorem rest_dvd (hS : PrimeSet S) {M : ℕ} (hM : M ≠ 0) : rest S M ∣ M :=
  Dvd.intro _ (rest_mul hS hM)

theorem rest_coprime (hS : PrimeSet S) {M : ℕ} (hM : M ≠ 0) {p : ℕ} (hp : p ∈ S) :
    p.Coprime (rest S M) := by
  rw [(hS p hp).coprime_iff_not_dvd]
  intro d
  have h := congrArg (fun n => n.factorization p) (rest_mul hS hM)
  rw [Nat.factorization_mul (rest_pos hS hM).ne' (prod_pow_pos hS _).ne', Finsupp.add_apply,
    fac_prod hS, ite_eq_left hp] at h
  have := (hS p hp).factorization_pos_of_dvd (rest_pos hS hM).ne' d
  omega

/-- Congruence modulo `M` is the conjunction of the congruences modulo `p^{e_p}` and `M_0`. -/
theorem modEq_split (hS : PrimeSet S) {M : ℕ} (hM : M ≠ 0) (a b : ℕ) :
    a ≡ b [MOD M] ↔ (∀ p ∈ S, a ≡ b [MOD p ^ M.factorization p]) ∧ a ≡ b [MOD rest S M] := by
  have aux (T : Finset ℕ) (hT : T ⊆ S) : a ≡ b [MOD ∏ p ∈ T, p ^ M.factorization p] ↔
      ∀ p ∈ T, a ≡ b [MOD p ^ M.factorization p] := by
    induction T using Finset.induction_on with
    | empty => simp [Nat.modEq_one]
    | @insert p T hp ih =>
      have hT' : T ⊆ S := fun q hq => hT (mem_insert_of_mem hq)
      rw [prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul, ih hT', forall_mem_insert]
      apply Nat.coprime_prod_right_iff.2
      intro q hq
      exact ((Nat.coprime_primes (hS p (hT (mem_insert_self _ _))) (hS q (hT' hq))).2
        (by rintro rfl; exact hp hq)).pow _ _
  have co : Nat.Coprime (rest S M) (∏ p ∈ S, p ^ M.factorization p) :=
    Nat.coprime_prod_right_iff.2 fun p hp => ((rest_coprime hS hM hp).pow_left _).symm
  conv_lhs => rw [← rest_mul hS hM]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul co, aux S subset_rfl, and_comm]

/-- For `m` with all its prime divisors in `S`, `m ∣ n` is the conjunction of the conditions
`p^{ν_p(m)} ∣ n`. -/
theorem dvd_iff_local {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (sup : ∀ q, q.Prime → q ∣ m → q ∈ S) :
    m ∣ n ↔ ∀ p ∈ S, p ^ m.factorization p ∣ n := by
  constructor
  · intro d p _
    exact (Nat.ordProj_dvd m p).trans d
  · intro h
    rw [← Nat.factorization_le_iff_dvd hm hn]
    intro q
    by_cases z : m.factorization q = 0
    · rw [z]; exact Nat.zero_le _
    have hq : q.Prime := by
      by_contra bad
      exact z (Nat.factorization_eq_zero_of_not_prime _ bad)
    have d : q ∣ m := Nat.dvd_of_factorization_pos z
    exact (hq.pow_dvd_iff_le_factorization hn).1 (h q (sup q hq d))

section Functions
variable (F : Type*) [Field F] (S)

/-- The product `∏_p (ν_p(n) - ν_p(m))^{β_p}`. -/
def poly (β : S → ℕ) (m n : ℕ) : F :=
  ∏ p : S, ((n.factorization p : F) - (m.factorization p : F)) ^ β p

/-- The printed weight `w_{β,m,r}`. -/
def wt (M : ℕ) (β : S → ℕ) (m r : ℕ) (n : ℕ+) : F :=
  if m ∣ (n : ℕ) ∧ (n : ℕ) / m % M = r then poly S F β m n else 0

/-- The coefficients of `Φ_β(ζ z^m)`. -/
def rot (β : S → ℕ) (m : ℕ) (ζ : F) (n : ℕ+) : F :=
  if m ∣ (n : ℕ) then ζ ^ ((n : ℕ) / m) * poly S F β m n else 0

/-- The indicator of the residue `s` modulo `N`. -/
def res (N s : ℕ) (n : ℕ+) : F := if (n : ℕ) % N = s then 1 else 0

/-- The function `1_Γ y^γ` of the product cell `Γ` with cell `κ_p` at `p` and residue `s` modulo `M_0`;
`y_p = ν_p(n) - ν_p(L)`. -/
def bas (L M : ℕ) (κ : S → ℕ × ℕ) (γ : S → ℕ) (s : ℕ) : ℕ+ → F :=
  (∏ p : S, loc F p (L.factorization p) (p ^ M.factorization p) (κ p) (γ p)) * res F (rest S M) s

variable {S} {F}

theorem bas_apply (L M : ℕ) (κ : S → ℕ × ℕ) (γ : S → ℕ) (s : ℕ) (n : ℕ+) :
    bas S F L M κ γ s n =
      if (∀ p : S, cell p (L.factorization p) (p ^ M.factorization p) n = κ p) ∧
        (n : ℕ) % rest S M = s
      then ∏ p : S, (((n : ℕ).factorization p : F) - (L.factorization p : F)) ^ γ p else 0 := by
  classical
  unfold bas
  rw [Pi.mul_apply, Finset.prod_apply]
  unfold loc res
  rw [Fintype.prod_ite_zero, mul_ite, mul_one, mul_zero]
  by_cases a : (n : ℕ) % rest S M = s
  · simp only [a, and_true, ite_true]
  · simp only [a, and_false, ite_false]

/-! ### Fourier inversion -/

theorem rot_eq_sum {M : ℕ} (hM : 0 < M) (β : S → ℕ) (m : ℕ) {ζ : F} (hζ : ζ ^ M = 1) :
    rot S F β m ζ = ∑ r ∈ range M, ζ ^ r • wt S F M β m r := by
  funext n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold rot wt
  by_cases d : m ∣ (n : ℕ)
  · rw [ite_eq_left d, Finset.sum_eq_single ((n : ℕ) / m % M)]
    · rw [ite_eq_left ⟨d, rfl⟩, ← pow_eq_pow_mod _ hζ]
    · intro r _ hr
      rw [ite_eq_right (fun h => hr h.2.symm), mul_zero]
    · intro h
      exact absurd (mem_range.2 (Nat.mod_lt _ hM)) h
  · rw [ite_eq_right d]
    exact (Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (fun h => d h.1), mul_zero]).symm

theorem sum_root {M : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ M) (s : ℕ) :
    ∑ j ∈ range M, (ζ ^ s) ^ j = if M ∣ s then (M : F) else 0 := by
  by_cases d : M ∣ s
  · rw [ite_eq_left d, (hζ.pow_eq_one_iff_dvd s).2 d]
    simp
  · have ne : ζ ^ s ≠ 1 := fun h => d ((hζ.pow_eq_one_iff_dvd s).1 h)
    rw [ite_eq_right d, geom_sum_eq ne, ← pow_mul, mul_comm s M, pow_mul, hζ.pow_eq_one, one_pow,
      sub_self, zero_div]

theorem wt_eq_sum [CharZero F] {M : ℕ} (hM : 0 < M) (β : S → ℕ) (m : ℕ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ M) {r : ℕ} (hr : r < M) :
    wt S F M β m r =
      ∑ j ∈ range M, ((M : F)⁻¹ * (ζ ^ j) ^ (M - r)) • rot S F β m (ζ ^ j) := by
  have hM' : (M : F) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  funext n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold rot wt
  by_cases d : m ∣ (n : ℕ)
  · simp only [ite_eq_left d]
    have e : ∑ j ∈ range M, (M : F)⁻¹ * (ζ ^ j) ^ (M - r) *
        ((ζ ^ j) ^ ((n : ℕ) / m) * poly S F β m n) =
        (M : F)⁻¹ * (∑ j ∈ range M, (ζ ^ (M - r + (n : ℕ) / m)) ^ j) * poly S F β m n := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm _ j, mul_add, pow_add]
      ring
    rw [e, sum_root hζ]
    have iff : M ∣ M - r + (n : ℕ) / m ↔ (n : ℕ) / m % M = r := by
      generalize (n : ℕ) / m = t
      have key : (M - r + t + r) = t + M := by omega
      constructor
      · intro h
        have h1 : M - r + t + r ≡ 0 + r [MOD M] :=
          Nat.ModEq.add_right r ((Nat.modEq_zero_iff_dvd).2 h)
        rw [key, zero_add] at h1
        have h2 : (t + M) % M = r % M := h1
        rwa [Nat.add_mod_right, Nat.mod_eq_of_lt hr] at h2
      · intro h
        have h1 : M - r + t + r ≡ 0 + r [MOD M] := by
          rw [key, zero_add]
          change (t + M) % M = r % M
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr, h]
        exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' r h1)
    by_cases h : (n : ℕ) / m % M = r
    · rw [ite_eq_left ⟨d, h⟩, ite_eq_left (iff.2 h), inv_mul_cancel₀ hM', one_mul]
    · rw [ite_eq_right (fun k => h k.2), ite_eq_right (fun k => h (iff.1 k)), mul_zero, zero_mul]
  · rw [ite_eq_right (fun h => d h.1)]
    exact (Finset.sum_eq_zero fun j _ => by rw [ite_eq_right d, mul_zero]).symm

/-! ### Products of local conditions -/

theorem prod_gen_apply (q : S → ℕ) (N : ℕ) (β i ρ : S → ℕ) (s : ℕ) (n : ℕ+) :
    ((∏ p : S, gen F p (q p) (β p) (i p) (ρ p)) * res F N s) n =
      if (∀ p : S, (p : ℕ) ^ i p ∣ (n : ℕ) ∧ (n : ℕ) / (p : ℕ) ^ i p % q p = ρ p) ∧
        (n : ℕ) % N = s
      then ∏ p : S, (((n : ℕ).factorization p : F) - (i p : F)) ^ β p else 0 := by
  classical
  rw [Pi.mul_apply, Finset.prod_apply]
  unfold gen res
  rw [Fintype.prod_ite_zero, mul_ite, mul_one, mul_zero]
  by_cases a : (n : ℕ) % N = s
  · simp only [a, and_true, ite_true]
  · simp only [a, and_false, ite_false]

/-- The condition `m ∣ n`, `n/m ≡ r mod M` is a conjunction of local conditions at the primes of `S`
and a congruence modulo `M_0`. -/
theorem condition_iff (hS : PrimeSet S) {M m r n : ℕ} (hM : M ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (sup : ∀ q, q.Prime → q ∣ m → q ∈ S) :
    (m ∣ n ∧ n / m % M = r % M) ↔
      (∀ p : S, (p : ℕ) ^ m.factorization p ∣ n ∧ n / (p : ℕ) ^ m.factorization p %
        (p : ℕ) ^ M.factorization p =
          (m / (p : ℕ) ^ m.factorization p * r) % (p : ℕ) ^ M.factorization p) ∧
      n % rest S M = (m * r) % rest S M := by
  have cop : (rest S M).Coprime m := by
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro q hq d1 d2
    have := rest_coprime hS hM (sup q hq d1)
    exact hq.one_lt.ne' (Nat.dvd_one.1 (this ▸ Nat.dvd_gcd dvd_rfl d2))
  by_cases d : m ∣ n
  · obtain ⟨t, rfl⟩ := d
    have q1 : m * t / m = t := Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)
    have q2 (p : ℕ) : m * t / p ^ m.factorization p = m / p ^ m.factorization p * t :=
      (Nat.div_mul_right_comm (Nat.ordProj_dvd m p) t).symm
    have loc (p : ℕ) (hp : p ∈ S) :
        (m * t / p ^ m.factorization p % p ^ M.factorization p =
          (m / p ^ m.factorization p * r) % p ^ M.factorization p) ↔
        t ≡ r [MOD p ^ M.factorization p] := by
      rw [q2]
      constructor
      · intro h
        exact Nat.ModEq.cancel_left_of_coprime
          ((Nat.coprime_ordCompl (hS p hp) hm).pow_left _) h
      · intro h
        exact Nat.ModEq.mul_left _ h
    have glob : (m * t % rest S M = (m * r) % rest S M) ↔ t ≡ r [MOD rest S M] :=
      ⟨fun h => Nat.ModEq.cancel_left_of_coprime cop h, fun h => Nat.ModEq.mul_left _ h⟩
    rw [q1, glob]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨h1, h2⟩ := (modEq_split hS hM t r).1 h
      exact ⟨fun p => ⟨(Nat.ordProj_dvd m p).trans (dvd_mul_right _ _),
        (loc p p.property).2 (h1 p p.property)⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨dvd_mul_right _ _, (modEq_split hS hM t r).2
        ⟨fun p hp => (loc p hp).1 (h1 ⟨p, hp⟩).2, h2⟩⟩
  · constructor
    · exact fun h => absurd h.1 d
    · rintro ⟨h, _⟩
      exact absurd ((dvd_iff_local hm hn sup).2 fun p hp => (h ⟨p, hp⟩).1) d

/-- `w_{β,m,r}` as a product. -/
theorem wt_eq_prod (hS : PrimeSet S) {M m : ℕ} (r : ℕ) (hM : M ≠ 0) (hm : m ≠ 0)
    (sup : ∀ q, q.Prime → q ∣ m → q ∈ S) (β : S → ℕ) :
    wt S F M β m (r % M) =
      (∏ p : S, gen F p ((p : ℕ) ^ M.factorization p) (β p) (m.factorization p)
        ((m / (p : ℕ) ^ m.factorization p * r) % (p : ℕ) ^ M.factorization p)) *
      res F (rest S M) ((m * r) % rest S M) := by
  funext n
  rw [prod_gen_apply]
  unfold wt poly
  simp only [condition_iff hS hM hm n.ne_zero sup]

/-! ### The two spans -/

variable (S F) in
/-- The functions `rot F S β m ζ` with `m ∣ L`, `ζ^M = 1`. -/
def rotSet (L M : ℕ) (β : S → ℕ) : Set (ℕ+ → F) :=
  {f | ∃ m, m ∣ L ∧ ∃ ζ : F, ζ ^ M = 1 ∧ f = rot S F β m ζ}

variable (S F) in
/-- The functions `1_Γ y^γ`, `γ ≤ β`, `supp γ ⊆ F(Γ)`. -/
def basSet (L M : ℕ) (β : S → ℕ) : Set (ℕ+ → F) :=
  {f | ∃ γ ≤ β, ∃ κ : S → ℕ × ℕ,
    (∀ p : S, κ p ∈ cells (L.factorization p) ((p : ℕ) ^ M.factorization p)) ∧
    (∀ p : S, γ p ≠ 0 → κ p = (L.factorization p, 0)) ∧
    ∃ s < rest S M, f = bas S F L M κ γ s}

theorem prod_mem_prod {A ι : Type*} [CommRing A] [Algebra F A] (s : Finset ι)
    (N : ι → Submodule F A) (x : ι → A) (h : ∀ i ∈ s, x i ∈ N i) :
    ∏ i ∈ s, x i ∈ ∏ i ∈ s, N i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    exact Submodule.one_le.1 le_rfl
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact Submodule.mul_mem_mul (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sup_of_dvd {L m : ℕ} (hLS : ∀ q, q.Prime → q ∣ L → q ∈ S) (d : m ∣ L) :
    ∀ q, q.Prime → q ∣ m → q ∈ S := fun q hq h => hLS q hq (h.trans d)

/-- A product of local conditions with exponents `i_p ≤ ν_p(L)` is zero or a printed weight. -/
theorem prod_gen_mem [CharZero F] (hS : PrimeSet S) {L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0)
    (hLS : ∀ q, q.Prime → q ∣ L → q ∈ S) {ζ : F} (hζ : IsPrimitiveRoot ζ M)
    (β i ρ : S → ℕ) (hi : ∀ p : S, i p ≤ L.factorization p) (s : ℕ) :
    (∏ p : S, gen F p ((p : ℕ) ^ M.factorization p) (β p) (i p) (ρ p)) * res F (rest S M) s ∈
      Submodule.span F (rotSet S F L M β) := by
  classical
  by_cases ex : ∃ n : ℕ+, (∀ p : S, (p : ℕ) ^ i p ∣ (n : ℕ) ∧
      (n : ℕ) / (p : ℕ) ^ i p % (p : ℕ) ^ M.factorization p = ρ p) ∧ (n : ℕ) % rest S M = s
  · obtain ⟨n, h1, h2⟩ := ex
    let j : ℕ → ℕ := fun p => if h : p ∈ S then i ⟨p, h⟩ else 0
    have hj (p : S) : j p = i p := dite_eq_left p.property
    let m := ∏ p ∈ S, p ^ j p
    have hm : m ≠ 0 := (prod_pow_pos hS j).ne'
    have fm (p : S) : m.factorization p = i p := by
      rw [fac_prod hS j p, ite_eq_left p.property, hj]
    have dL : m ∣ L := by
      rw [← Nat.factorization_le_iff_dvd hm hL]
      intro q
      by_cases hq : q ∈ S
      · exact (fm ⟨q, hq⟩).trans_le (hi ⟨q, hq⟩)
      · rw [fac_prod hS j q, ite_eq_right hq]
        exact Nat.zero_le _
    have sup := sup_of_dvd hLS dL
    have dn : m ∣ (n : ℕ) := (dvd_iff_local hm n.ne_zero sup).2 fun p hp => by
      rw [fm ⟨p, hp⟩]
      exact (h1 ⟨p, hp⟩).1
    have W := wt_eq_prod (F := F) hS ((n : ℕ) / m) hM hm sup β
    have r1 (p : S) : (m / (p : ℕ) ^ m.factorization p * ((n : ℕ) / m)) %
        (p : ℕ) ^ M.factorization p = ρ p := by
      rw [Nat.div_mul_right_comm (Nat.ordProj_dvd m p), Nat.mul_div_cancel' dn, fm p]
      exact (h1 p).2
    have r2 : (m * ((n : ℕ) / m)) % rest S M = s := by
      rw [Nat.mul_div_cancel' dn]
      exact h2
    simp only [r1, r2] at W
    simp only [fm] at W
    rw [← W, wt_eq_sum (Nat.pos_of_ne_zero hM) β m hζ (Nat.mod_lt _ (Nat.pos_of_ne_zero hM))]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨m, dL, ζ ^ k, ?_, rfl⟩)
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · have z : (∏ p : S, gen F p ((p : ℕ) ^ M.factorization p) (β p) (i p) (ρ p)) *
        res F (rest S M) s = 0 := by
      funext n
      rw [prod_gen_apply, ite_eq_right (fun h => ex ⟨n, h⟩)]
      rfl
    rw [z]
    exact Submodule.zero_mem _

open scoped Pointwise in
/-- Every `1_Γ y^γ` with `supp γ ⊆ F(Γ)` is a combination of the functions `rot F S γ m ζ`. -/
theorem bas_mem_span [CharZero F] (hS : PrimeSet S) {L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0)
    (hLS : ∀ q, q.Prime → q ∣ L → q ∈ S) {ζ : F} (hζ : IsPrimitiveRoot ζ M)
    {κ : S → ℕ × ℕ} {γ : S → ℕ}
    (hκ : ∀ p : S, κ p ∈ cells (L.factorization p) ((p : ℕ) ^ M.factorization p))
    (hγ : ∀ p : S, γ p ≠ 0 → κ p = (L.factorization p, 0)) (s : ℕ) :
    bas S F L M κ γ s ∈ Submodule.span F (rotSet S F L M γ) := by
  have h1 : bas S F L M κ γ s ∈
      (∏ p : S, Submodule.span F (genSet F p (L.factorization p) ((p : ℕ) ^ M.factorization p)
        (γ p))) * Submodule.span F {res F (rest S M) s} :=
    Submodule.mul_mem_mul
      (prod_mem_prod _ _ _ fun p _ => loc_mem_span F (hS p p.property) (hκ p) (hγ p))
      (Submodule.mem_span_singleton_self _)
  rw [Submodule.prod_span, Submodule.span_mul_span] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro f ⟨g, hg, r, hr, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hg
  rw [Set.mem_singleton_iff] at hr
  subst hr
  choose i hi ρ hρ using fun p : S => hx (mem_univ p)
  have e : ∏ p : S, x p = ∏ p : S, gen F p ((p : ℕ) ^ M.factorization p) (γ p) (i p) (ρ p) :=
    Finset.prod_congr rfl fun p _ => hρ p
  change (∏ p : S, x p) * _ ∈ _
  rw [e]
  exact prod_gen_mem hS hL hM hLS hζ γ i ρ hi s

open scoped Pointwise in
/-- Every `rot F S β m ζ` is a combination of functions `1_Γ y^γ` with `γ ≤ β`, `supp γ ⊆ F(Γ)`. -/
theorem rot_mem_span (hS : PrimeSet S) {L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0)
    (hLS : ∀ q, q.Prime → q ∣ L → q ∈ S) (β : S → ℕ) {m : ℕ} (d : m ∣ L) {ζ : F}
    (hζ : ζ ^ M = 1) :
    rot S F β m ζ ∈ Submodule.span F (basSet S F L M β) := by
  have hm : m ≠ 0 := fun h => hL (Nat.eq_zero_of_zero_dvd (h ▸ d))
  rw [rot_eq_sum (Nat.pos_of_ne_zero hM) β m hζ]
  refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
  have W := wt_eq_prod (F := F) hS r hM hm (sup_of_dvd hLS d) β
  rw [Nat.mod_eq_of_lt (mem_range.1 hr)] at W
  have h1 : wt S F M β m r ∈
      (∏ p : S, Submodule.span F (locSet F p (L.factorization p) ((p : ℕ) ^ M.factorization p)
        (β p))) * Submodule.span F {res F (rest S M) ((m * r) % rest S M)} := by
    rw [W]
    refine Submodule.mul_mem_mul (prod_mem_prod _ _ _ fun p _ => ?_)
      (Submodule.mem_span_singleton_self _)
    exact gen_mem_span F (hS p p.property)
      ((Nat.factorization_le_iff_dvd hm hL).2 d p)
  rw [Submodule.prod_span, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro f ⟨g, hg, r', hr', rfl⟩
  obtain ⟨x, hx, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hg
  rw [Set.mem_singleton_iff] at hr'
  subst hr'
  choose κ hκ γ hγ zero e using fun p : S => hx (mem_univ p)
  refine ⟨γ, hγ, κ, hκ, zero, (m * r) % rest S M, Nat.mod_lt _ (rest_pos hS hM), ?_⟩
  change (∏ p : S, x p) * _ = _
  rw [bas, Finset.prod_congr rfl fun p _ => e p]

end Functions

end
end CandidateI.Weights
