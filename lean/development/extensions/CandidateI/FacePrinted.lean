import StableI.FaceLocalBound
import ArticleOne.I4BaseOperators
import ArticleOne.I4ContactoCanonical
import ArticleOne.I4DescensoPlaceConvergence

/-!
# Theorems 2.8 (`face`) and 8.1 (`localbound`, face case) with the printed hypothesis

The stable statements `StableI.Face.specializes` (Theorem 2.8) and `StableI.Face.faceLocalAtPlace`
(Theorem 8.1 under the face condition) start from a presentation `Effective.Data` of each series and
from the condition `I4Contacto.Angles.FaceSupport`, with bases given as exponent vectors over `S`
and the printed constant `C` split into `loss` and `U`. Here the hypothesis is the printed one:

* the series are `f i = F_{B i}` for symbols `B i` (Section 2: a vector of fractions regular at the
  origin, indexed by finitely many seeds; `I4Base.Operators.action hs (B i)` is `F_{B i}`: on every
  row of primitive index `y` the monomial `X^a` acts as `V_{s(a)}`, `Manuscript.operateRow_profile`);
* the support is the set of `s(a)` with `[X^a] B_{i,Θ} ≠ 0` for some `i` and some seed `Θ`;
* every supported `s` satisfies (i) `s / (p^{ν_p(s)} q^{ν_q(s)}) ≤ C`, or (ii)
  `ν_p(s) log p ≥ c log s − C`, or (iii) `s = u b_k^j` with `1 ≤ u ≤ C`, `j ∈ ℕ`, for finitely many
  integers `b_k > 1` (arbitrary: they may have prime factors outside `S`, need not be primitive or
  distinct).

The derivation (`printed_to_formal`): a common denominator `D` of the entries gives the presentation
with `U = B` (`I4Base.Operators.commonVector`, `action_clear`), so the formal support is the printed
one by definition; a base with a prime factor outside `S` only occurs with `j = 0`, and then (i)
holds; `loss = C` (as `C ≤ e^C`) and `U = ⌊C⌋`. Primitivity and distinctness of the bases are not
needed: the stable theorems do not assume them.
-/

noncomputable section

namespace CandidateI.FacePrinted

open ArticleI ArticleI.Manuscript I4Contacto Real
open scoped Classical

variable {S : Alphabet}

/-- The exponent vector over `S` of a positive integer (its valuations at the primes of `S`). -/
def expVec (S : Alphabet) (b : ℕ) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p : S => b.factorization p)

theorem index_expVec {b : ℕ} (hb : b ≠ 0) (hS : b.primeFactors ⊆ S) :
    index S (expVec S b) = b := by
  show ∏ p : S, (p : ℕ) ^ (b.factorization p) = b
  rw [Finset.prod_coe_sort S (fun p => p ^ b.factorization p)]
  have h0 : ∀ x ∈ S, x ∉ b.primeFactors → x ^ b.factorization x = 1 := by
    intro x _ hx
    have : b.factorization x = 0 :=
      (Nat.factorization_eq_zero_iff _ _).mpr (by rw [Nat.mem_primeFactors] at hx; tauto)
    rw [this, pow_zero]
  rw [← Finset.prod_subset hS h0]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hb]
  rw [Finsupp.prod, Nat.support_factorization]

theorem prime_dvd_index (hs : PrimeSet S) {ℓ : ℕ} (hℓ : ℓ.Prime) {e : S →₀ ℕ}
    (h : ℓ ∣ index S e) : ℓ ∈ S := by
  unfold index at h
  obtain ⟨r, -, hr⟩ := (Prime.dvd_finsetProd_iff hℓ.prime _).mp h
  have := (Nat.prime_dvd_prime_iff_eq hℓ (hs r r.property)).mp (hℓ.dvd_of_dvd_pow hr)
  rw [this]
  exact r.property

/-- `I4Base.Operators.action hs B` is the printed `F_B = ∑_{Θ,a} [X^a]B_Θ Θ(z^{s(a)})`: every
`n ≥ 1` is `s(e) y` with `y` prime to `S`, and the coefficient of `z^{s(e) y}` is
`∑_Θ ∑_{a + a' = e} [X^a]B_Θ · [z^{s(a') y}]Θ` (the terms with `s(a) ∣ n`); the constant
coefficient is `0` (`I4Base.Operators.action_zero`). -/
theorem action_coeff (hs : PrimeSet S) {L : Labels} (B : L → RowRing S) {y : ℕ}
    (hy : PrimitiveIndex S y) (e : S →₀ ℕ) :
    PowerSeries.coeff (index S e * y) (I4Base.Operators.action hs B) =
      ∑ j : L, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e,
        MvPowerSeries.coeff x.1 (B j) * PowerSeries.coeff (index S x.2 * y) (basisSeed j.val) := by
  rw [← profileCoeff, I4Base.Operators.action, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [operateRow_profile hs _ _ hy, MvPowerSeries.coeff_mul]
  rfl

/-- The presentation of `g = F_B` given by a common denominator `D` of the entries of `B`. -/
def data (hs : PrimeSet S) {L : Labels} {g : Series} (B : L → RowRing S) (D : MvPolynomial S K)
    (N : L → MvPolynomial S K) (one : MvPolynomial.constantCoeff D = 1)
    (hDN : ∀ j, (D : RowRing S) * B j = N j) (sym : g = I4Base.Operators.action hs B) :
    Effective.Data S g where
  L := L
  Q := D
  unit := by rw [one]; exact one_ne_zero
  N := N
  eq := by rw [sym]; exact I4Base.Operators.action_clear hs B D N hDN
  U := B
  row := hDN

/-- The printed support of a list of symbols: the dilations `s(a)` with `[X^a] B_{i,Θ} ≠ 0`. -/
def PrintedSupport {I : Type} {L : Labels} (B : I → L → RowRing S) (s : ℕ) : Prop :=
  ∃ (i : I) (j : L) (a : S →₀ ℕ), s = index S a ∧ MvPowerSeries.coeff a (B i j) ≠ 0

/-- The printed condition (i), (ii) or (iii) of Theorem 2.8 on a dilation `s`. -/
def PrintedFace (p q : ℕ) (c C : ℝ) {ι : Type} (b : ι → ℕ) (s : ℕ) : Prop :=
  (s : ℝ) / ((p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q) ≤ C ∨
    c * log s - C ≤ (s.factorization p : ℝ) * log p ∨
    ∃ (k : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ C ∧ s = u * b k ^ j

variable {I : Type} [Fintype I] {f : I → Series}

/-- From the printed hypothesis to the formal one: a presentation whose support is the printed
support, bases over `S` with index `> 1`, and `FaceSupport` with `loss = C`, `U = ⌊C⌋`. -/
theorem printed_to_formal (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) {c C : ℝ}
    {ι : Type} (b : ι → ℕ) (hb : ∀ k, 1 < b k)
    (cond : ∀ s, PrintedSupport B s → PrintedFace p q c C b s) :
    ∃ (a : ∀ i, Effective.Data S (f i)) (base : ι → Expn S),
      (∀ t, Effective.support a t ↔ PrintedSupport B t) ∧ (∀ k, 1 < index S (base k)) ∧
      Angles.FaceSupport base p q c C ⌊C⌋₊ (Effective.support a) := by
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  let a : ∀ i, Effective.Data S (f i) := fun i => data hs (B i) D (N i) one (hDN i) (sym i)
  let b' : ι → ℕ := fun k => if (b k).primeFactors ⊆ S then b k else p
  have bpos : ∀ k, (b k).primeFactors ⊆ S → b' k = b k := fun k h => ite_eq_left h
  have bneg : ∀ k, ¬(b k).primeFactors ⊆ S → b' k = p := fun k h => ite_eq_right h
  have b'S : ∀ k, (b' k).primeFactors ⊆ S := by
    intro k
    by_cases h : (b k).primeFactors ⊆ S
    · rw [bpos k h]; exact h
    · rw [bneg k h, (hs p hpS).primeFactors]
      exact Finset.singleton_subset_iff.mpr hpS
  have b'ne : ∀ k, b' k ≠ 0 := by
    intro k
    by_cases h : (b k).primeFactors ⊆ S
    · rw [bpos k h]; have := hb k; omega
    · rw [bneg k h]; exact (hs p hpS).ne_zero
  have idx : ∀ k, index S (expVec S (b' k)) = b' k := fun k => index_expVec (b'ne k) (b'S k)
  have pp : (0 : ℝ) < p := by exact_mod_cast (hs p hpS).pos
  have qq : (0 : ℝ) < q := by exact_mod_cast (hs q hqS).pos
  have hden1 : ∀ m m' : ℕ, 1 ≤ (p : ℝ) ^ m * (q : ℝ) ^ m' := by
    intro m m'
    have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hpS).one_lt.le
    have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (hs q hqS).one_lt.le
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ p1) (one_le_pow₀ q1)
  have hCe : C ≤ exp C := by linarith [Real.add_one_le_exp C]
  refine ⟨a, fun k => expVec S (b' k), fun t => Iff.rfl, fun k => ?_, ?_⟩
  · show 1 < index S (expVec S (b' k))
    rw [idx k]
    by_cases h : (b k).primeFactors ⊆ S
    · rw [bpos k h]; exact hb k
    · rw [bneg k h]; exact (hs p hpS).one_lt
  intro t ht
  have hsup : PrintedSupport B t := ht
  have hden : 0 < (p : ℝ) ^ t.factorization p * (q : ℝ) ^ t.factorization q :=
    mul_pos (pow_pos pp _) (pow_pos qq _)
  rcases cond t hsup with h1 | h2 | ⟨k, u, n, hu1, huC, hsu⟩
  · left
    calc (t : ℝ) ≤ C * ((p : ℝ) ^ t.factorization p * (q : ℝ) ^ t.factorization q) :=
          (div_le_iff₀ hden).mp h1
      _ ≤ exp C * ((p : ℝ) ^ t.factorization p * (q : ℝ) ^ t.factorization q) :=
          mul_le_mul_of_nonneg_right hCe hden.le
      _ = _ := mul_comm _ _
  · exact Or.inr (Or.inl h2)
  · by_cases hk : (b k).primeFactors ⊆ S
    · refine Or.inr (Or.inr ⟨k, u, n, hu1, Nat.le_floor huC, ?_⟩)
      show t = u * index S (expVec S (b' k)) ^ n
      rw [idx k, bpos k hk]
      exact hsu
    · obtain ⟨_, _, e, ht, -⟩ := hsup
      obtain ⟨ℓ, hℓ, hℓS⟩ := Finset.not_subset.mp hk
      have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
      have hn : n = 0 := by
        by_contra hn
        have h1 : ℓ ∣ t := by
          rw [hsu]
          exact Dvd.dvd.mul_left (dvd_pow (Nat.dvd_of_mem_primeFactors hℓ) hn) u
        rw [ht] at h1
        exact hℓS (prime_dvd_index hs hℓp h1)
      have htu : (t : ℝ) = u := by rw [hsu, hn, pow_zero, mul_one]
      left
      calc (t : ℝ) = u := htu
        _ ≤ C := huC
        _ ≤ exp C := hCe
        _ ≤ _ := le_mul_of_one_le_left (exp_pos C).le (hden1 _ _)

/-- The series of a list given by symbols are solutions on `S` (`I4Base.Operators.solutions`). -/
theorem solutions_of_symbols (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (sym : ∀ i, f i = I4Base.Operators.action hs (B i)) :
    ∀ i, SolutionOn S (f i) := by
  intro i
  rw [sym i]
  exact I4Base.Operators.solutions hs B reg i

/-- The class rank of the list (classes modulo the rational series, the rank in the conclusions)
is the rank of the classes of the symbols in `⊕_Θ R/A` (`I4Base.Operators.classRank`, the printed
class rank of Section 2), by `I4Base.Operators.actionRank`. The ideal in the conclusions,
`generators f α`, is identified with the ideal of the symbol-level affine forms by
`CandidateI.Thin.FinalStatement.idealForms_eq` (cited, not imported). -/
theorem classRank_symbols (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (sym : ∀ i, f i = I4Base.Operators.action hs (B i)) :
    ArticleI.classRank f = I4Base.Operators.classRank B := by
  rw [show f = fun i => I4Base.Operators.action hs (B i) from funext sym]
  exact I4Base.Operators.actionRank hs B reg

/-- **Theorem 2.8 (`face`), printed hypothesis.** Distinct primes `p, q ∈ S`, `c > 0`, `C ≥ 1`,
finitely many integers `b_k > 1`; the series of the list have symbols `B i` (`f i = F_{B i}`,
entries regular at the origin; they are then solutions on `S`, `solutions_of_symbols`); every
dilation in the support of the symbols satisfies (i), (ii) or (iii). Then, for every algebraic `α`
with `0 < |α| < 1` in the given complex embedding, the values converge and the value formula and
affine ideal assertion of Theorem 2.1(b) hold (`Specializes f α`; class rank as in
`classRank_symbols`). The hypothesis `C ≥ 1` is printed and not used. The seeds' conductors are
not required to be supported on `S` (more general than the text, which enlarges `S`). -/
theorem face_printed (hs : PrimeSet S) {α : K} (hx : InDisc α)
    {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (ne : p ≠ q) {c C : ℝ} (pc : 0 < c) (_hC : 1 ≤ C)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ k, 1 < b k)
    (cond : ∀ s, PrintedSupport B s → PrintedFace p q c C b s) :
    Specializes f α := by
  obtain ⟨a, base, -, pos, cover⟩ := printed_to_formal hs B reg sym hpS hqS b hb cond
  exact StableI.Face.specializes hs (solutions_of_symbols hs B reg sym) hx base pos (hs p hpS)
    (hs q hqS) ne pc a cover

/-- **Theorem 8.1 (`localbound`) under the face condition, printed hypothesis.** Same hypotheses
as `face_printed`; at every place `v` of a number field `E` with an embedding `φ` of `K` into the
completion and `0 < |α|_v < 1`, the conclusion `I4Contacto.Angles.FaceLocalBound φ f α` of
`StableI.Face.faceLocalAtPlace` (rank, affine ideal and the lower bound), with the values: every
series converges absolutely at `φ α` with sum `values51 φ α f i`, the numbers of the rank and ideal
statement (`I4Contacto.Absolute`, as `CandidateI.Places.atPlaceValues`). The seeds' conductors are
not required to be supported on `S` (more general than the text). -/
theorem faceLocal_printed {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (ne : p ≠ q) {c C : ℝ} (pc : 0 < c) (_hC : 1 ≤ C)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ k, 1 < b k)
    (cond : ∀ s, PrintedSupport B s → PrintedFace p q c C b s) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ Angles.FaceLocalBound φ f α := by
  have sol := solutions_of_symbols hs B reg sym
  obtain ⟨a, base, -, pos, cover⟩ := printed_to_formal hs B reg sym hpS hqS b hb cond
  exact ⟨fun i => ⟨hasValues51 hs sol φ lt i,
      I4Descenso.Specialization.converges φ (sol i) (φ α) lt⟩,
    StableI.Face.faceLocalAtPlace hs sol v φ nz lt base pos (hs p hpS) (hs q hqS) ne pc a cover⟩

end CandidateI.FacePrinted
