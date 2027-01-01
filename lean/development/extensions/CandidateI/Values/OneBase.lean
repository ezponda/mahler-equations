import CandidateI.Orbits.Criterion

/-!
# Article I, Remark 16.6 (One base; label `one`)

Printed text (`applications.tex`, lines 181 to 191): "Let `b ≥ 2` be an integer, enlarge `S` to contain its primes and
put `Z = X^{ν(b)}`. For `𝓜 = {b^j : j ∈ ℕ}` we have `A_𝓜 = K[Z]`. A linear `b`-Mahler equation over `ℂ(z)` for `F_B`,
even inhomogeneous, implies `Δ ∣ D(Z)` for some `0 ≠ D ∈ K[T]` by Proposition 16.5 and its proof. Conversely such a `D`
makes `D(V_b) F_B` rational. For instance, `b = 4` and `Δ = (1 - X_2)²` give the multiple `(1 - X_2²)²`. For `G` in (pas)
the support of `1 - X_2 - X_3` spans a plane, so `G` satisfies no such equation in any base."

* `MahlerEquation b E F`: a linear `b`-Mahler equation over `E(z)` for `F`, homogeneous or not.
* `base_algebra`: `A_𝓜 = K[Z]` for `𝓜 = {b^j}`.
* `exists_divisor`: such an equation for `F_B` gives `D ≠ 0` with `Δ ∣ D(Z)`; `E` is any field containing `K`.
* `rational_of_divisor`: conversely `D(V_b) F_B ∈ K(z)`.
* `mahlerEquation_iff`: the equivalence.
* `base_four`, `base_four_rational`: the example `b = 4`.
* `support_plane`: the support of `1 - X_2 - X_3` spans a plane.
* `pascal_no_equation`: the series `G` has no equation in any base.

The data `den`, `num`, `Δ` of the symbol `B` are those of `Orbits.Criterion.orbitcriterion`; every symbol has them
(`Orbits.Criterion.exists_denominators`). No external input is used.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset MvPolynomial
open BetaI
open scoped Classical

namespace CandidateI.Values
noncomputable section

variable {S : Alphabet} {L : Labels}

/-! ### The monomial `Z` and the operator `D(V_b)` -/

/-- `Z = X^{ν(b)} = ∏_{p ∈ S} X_p^{ν_p(b)}`. -/
def baseMonomial (S : Alphabet) (b : ℕ) : MvPolynomial S K := ∏ p : S, X p ^ b.factorization p

/-- `D(V_b) F = ∑_j d_j F(z^{b^j})` for `D = ∑_j d_j T^j ∈ K[T]`. -/
def baseOperator (b : ℕ) (D : Polynomial K) (F : Series) : Series :=
  D.sum fun j d => d • ArticleI.V (b ^ j) F

/-- A linear `b`-Mahler equation over `E(z)` for `F`, homogeneous or not:
`∑_{j ≤ n} q_j(z) F(z^{b^j}) = r(z)` in `E((z))`, with `q_0, …, q_n, r ∈ E(z)` and the `q_j` not all zero. -/
def MahlerEquation (b : ℕ) (E : Type) [Field E] [Algebra K E] (F : Series) : Prop :=
  ∃ (n : ℕ) (q : Fin (n + 1) → FractionRing (Polynomial E)) (r : FractionRing (Polynomial E)), q ≠ 0 ∧
    ∑ j, CoeffExtension.rationalLaurent (q j) *
        (Functional.formalMap (ArticleI.V (b ^ (j : ℕ)) F) : LaurentSeries E) =
      CoeffExtension.rationalLaurent r

theorem baseMonomial_eq (hs : PrimeSet S) {b : ℕ} {g : Expn S} (hg : index S g = b) :
    baseMonomial S b = PowerBasis.term g := by
  rw [baseMonomial, PowerBasis.term, MvPolynomial.monomial_eq, C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← hg, indexFactor hs]

theorem index_nsmul (g : Expn S) (j : ℕ) : index S (j • g) = index S g ^ j := by
  simp only [index, Finsupp.smul_apply, smul_eq_mul]
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p _ => by rw [mul_comm, pow_mul]

theorem term_pow (g : Expn S) (j : ℕ) : PowerBasis.term g ^ j = PowerBasis.term (j • g) := by
  rw [PowerBasis.term, monomial_pow, one_pow]
  rfl

theorem index_single (p : S) (k : ℕ) : index S (Finsupp.single p k) = (p : ℕ) ^ k := by
  unfold index
  rw [Finset.prod_eq_single p (fun q _ hq => by rw [Finsupp.single_eq_of_ne hq, pow_zero])
    (fun h => absurd (Finset.mem_univ p) h), Finsupp.single_eq_same]

theorem baseOperator_eq (b : ℕ) (D : Polynomial K) (F : Series) {N : ℕ} (hN : D.natDegree < N) :
    baseOperator b D F = ∑ j ∈ Finset.range N, D.coeff j • ArticleI.V (b ^ j) F := by
  unfold baseOperator
  exact Polynomial.sum_over_range' (f := fun j d => d • ArticleI.V (b ^ j) F) D (fun _ => zero_smul K _) N hN

theorem aeval_base (hs : PrimeSet S) {b : ℕ} {g : Expn S} (hg : index S g = b) (D : Polynomial K) {N : ℕ}
    (hN : D.natDegree < N) :
    Polynomial.aeval (baseMonomial S b) D = ∑ j ∈ Finset.range N, D.coeff j • PowerBasis.term (j • g) := by
  rw [Polynomial.aeval_eq_sum_range' hN]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [baseMonomial_eq hs hg, term_pow]

theorem baseMonomial_pow (S : Alphabet) (b j : ℕ) : baseMonomial S (b ^ j) = baseMonomial S b ^ j := by
  rw [baseMonomial, baseMonomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul]

/-- **Remark 16.6, "For `𝓜 = {b^j : j ∈ ℕ}` we have `A_𝓜 = K[Z]`"**, with `A_𝓜 = K[X^{ν(m)} : m ∈ 𝓜]` as in the proof of
Proposition 16.5; the elements of `K[Z]` are the `D(Z)`, `D ∈ K[T]`.
Uses: none. Difference: none. -/
theorem base_algebra (S : Alphabet) (b : ℕ) :
    Algebra.adjoin K (baseMonomial S '' (Submonoid.powers b : Set ℕ)) =
        Algebra.adjoin K {baseMonomial S b} ∧
      ∀ P : MvPolynomial S K, P ∈ Algebra.adjoin K {baseMonomial S b} ↔
        ∃ D : Polynomial K, Polynomial.aeval (baseMonomial S b) D = P := by
  refine ⟨le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_), fun P => ?_⟩
  · rintro _ ⟨m, ⟨j, rfl⟩, rfl⟩
    change baseMonomial S (b ^ j) ∈ Algebra.adjoin K {baseMonomial S b}
    rw [baseMonomial_pow]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton K _) j
  · exact Set.singleton_subset_iff.mpr ⟨b, Submonoid.mem_powers b, rfl⟩
  · rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Iff.rfl

/-! ### Linear relations -/

/-- A linear relation, homogeneous or not, among algebraically independent elements is trivial. -/
theorem no_linear_relation {R A ι : Type} [Field R] [CommRing A] [Algebra R A] [Fintype ι] {x : ι → A}
    (ind : AlgebraicIndependent R x) (q : ι → R) (r : R)
    (h : ∑ i, algebraMap R A (q i) * x i = algebraMap R A r) : q = 0 := by
  have z : aeval x ((∑ i, C (q i) * X i) - C r : MvPolynomial ι R) = 0 := by
    simp only [map_sub, map_sum, map_mul, aeval_C, aeval_X, h, sub_self]
  have p := (algebraicIndependent_iff.mp ind) _ z
  funext i
  have c : ((∑ i, C (q i) * X i) - C r : MvPolynomial ι R).coeff (Finsupp.single i 1) = 0 := by
    rw [p]
    rfl
  have c0 : (C r : MvPolynomial ι R).coeff (Finsupp.single i 1) = 0 := by
    rw [coeff_C]
    refine ite_eq_right fun e => ?_
    have := DFunLike.congr_fun e i
    simp at this
  rw [coeff_sub, c0, sub_zero, coeff_sum, Finset.sum_eq_single i] at c
  · simpa using c
  · intro j _ ne
    rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
    exact fun e => ne (Finsupp.single_left_injective one_ne_zero e)
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **Remark 16.6, first assertion.** Let the primes of `b ≥ 1` belong to `S`, `Z = X^{ν(b)}`, and let `Δ` be the least
common denominator of the symbol `B`, `Δ(0) = 1`. A linear `b`-Mahler equation over `E(z)` for `F_B`, homogeneous or
not, implies `Δ ∣ D(Z)` for some nonzero `D ∈ K[T]`.
Uses: none. Difference: stronger, `E` is any field containing `K` (the paper has `E = ℂ`). -/
theorem exists_divisor (hs : PrimeSet S) (B : L → RowRing S) (den num : L → MvPolynomial S K)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    (Δ : MvPolynomial S K) (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C)
    (unit : constantCoeff Δ = 1) {b : ℕ} (b0 : b ≠ 0) (hb : b.primeFactors ⊆ S)
    (E : Type) [Field E] [Algebra K E] (h : MahlerEquation b E (action hs B)) :
    ∃ D : Polynomial K, D ≠ 0 ∧ Δ ∣ Polynomial.aeval (baseMonomial S b) D := by
  obtain ⟨n, q, r, qne, rel⟩ := h
  obtain ⟨g, hg⟩ := indexCovers hs (Nat.pos_of_ne_zero b0) hb
  let A : Fin (n + 1) → L → RowRing S := fun i j => (PowerBasis.term ((i : ℕ) • g) : RowRing S) * B j
  have act (i : Fin (n + 1)) : action hs (A i) = ArticleI.V (b ^ (i : ℕ)) (action hs B) := by
    rw [← hg, ← index_nsmul]
    exact Orbits.translate hs B _
  have reg (i : Fin (n + 1)) (j : L) : RegularOperator S (A i j) := by
    obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm Δ).mpr (dvd_refl Δ) j)
    exact ⟨PowerBasis.term ((i : ℕ) • g) * w, Δ, unit, by
      rw [mul_left_comm, hw, MvPolynomial.coe_mul]⟩
  obtain ⟨c, hc, c0⟩ : ∃ c : Fin (n + 1) → K, (∀ J, ∑ i, c i • A i J ∈ polynomialRows S) ∧ c ≠ 0 := by
    by_contra none
    have li : ∀ c : Fin (n + 1) → K, (∀ J, ∑ i, c i • A i J ∈ polynomialRows S) → c = 0 :=
      fun c hc => by_contra fun c0 => none ⟨c, hc, c0⟩
    let _ : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
      CoeffExtension.rationalLaurent.toAlgebra
    have ind := Orbits.Independence.independent_of_classes hs A reg li E
    simp only [act] at ind
    exact qne (no_linear_relation ind q r rel)
  have dv := (Powers.rational_iff hs B den num eq red Δ lcm unit
    (fun i : Fin (n + 1) => (i : ℕ) • g) c).mp ((actionCriterion hs A reg c).mpr hc)
  refine ⟨∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ), fun z => c0 ?_, ?_⟩
  · funext i
    have h := congrArg (fun P : Polynomial K => P.coeff (i : ℕ)) z
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ ne
      rw [ite_eq_right (fun e => ne (Fin.ext e.symm)), mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  · have e : Polynomial.aeval (baseMonomial S b) (∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) =
        ∑ i : Fin (n + 1), c i • PowerBasis.term ((i : ℕ) • g) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, baseMonomial_eq hs hg, term_pow,
        Algebra.smul_def]
    rw [e]
    exact dv

/-- **Remark 16.6, second assertion**: "Conversely such a `D` makes `D(V_b) F_B` rational."
Uses: none. Difference: none (`D = 0` is allowed). -/
theorem rational_of_divisor (hs : PrimeSet S) (B : L → RowRing S) (den num : L → MvPolynomial S K)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    (Δ : MvPolynomial S K) (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C)
    (unit : constantCoeff Δ = 1) {b : ℕ} (b0 : b ≠ 0) (hb : b.primeFactors ⊆ S)
    (D : Polynomial K) (h : Δ ∣ Polynomial.aeval (baseMonomial S b) D) :
    baseOperator b D (action hs B) ∈ rational := by
  obtain ⟨g, hg⟩ := indexCovers hs (Nat.pos_of_ne_zero b0) hb
  rw [aeval_base hs hg D (Nat.lt_succ_self _), Finset.sum_range] at h
  have k := (Powers.rational_iff hs B den num eq red Δ lcm unit
    (fun i : Fin (D.natDegree + 1) => (i : ℕ) • g) (fun i => D.coeff i)).mpr h
  rw [baseOperator_eq b D _ (Nat.lt_succ_self _), Finset.sum_range]
  have e (i : Fin (D.natDegree + 1)) : ArticleI.V (b ^ (i : ℕ)) (action hs B) =
      action hs (fun j => (PowerBasis.term ((i : ℕ) • g) : RowRing S) * B j) := by
    rw [← hg, ← index_nsmul]
    exact (Orbits.translate hs B _).symm
  simp only [e]
  exact k

/-- A power series in `K(z)` is the expansion of an element of `E(z)`. -/
theorem formal_of_rational {f : Series} (h : f ∈ rational) (E : Type) [Field E] [Algebra K E] :
    ∃ r : FractionRing (Polynomial E),
      (Functional.formalMap f : LaurentSeries E) = CoeffExtension.rationalLaurent r := by
  obtain ⟨N, D, D0, eq⟩ := h
  have hom : (Functional.formalMap (K := K) (L := E)).comp Polynomial.coeToPowerSeries.ringHom =
      (CoeffExtension.rationalLaurent (K := E)).comp (Functional.polyMap (K := K) (L := E)) := by
    apply Polynomial.ringHom_ext
    · intro a
      have c := PrincipalNotation.constants (E := E) a
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, c]
      rfl
    · rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        Orbits.Criterion.formal_X]
      simp [Functional.polyMap]
  have poly (p : Polynomial K) : (Functional.formalMap (p : Series) : LaurentSeries E) =
      CoeffExtension.rationalLaurent (Functional.polyMap (L := E) p) := RingHom.congr_fun hom p
  have inj : Function.Injective (Functional.polyMap (K := K) (L := E)) :=
    (IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E))).comp
      (Polynomial.map_injective (algebraMap K E) (algebraMap K E).injective)
  have Dne : Functional.polyMap (L := E) D ≠ 0 := by
    intro z
    have : D = 0 := inj (z.trans (map_zero _).symm)
    rw [this] at D0
    simp at D0
  refine ⟨Functional.polyMap (L := E) N / Functional.polyMap (L := E) D, ?_⟩
  have e := congrArg (Functional.formalMap (K := K) (L := E)) eq
  rw [map_mul, poly, poly] at e
  rw [map_div₀, eq_div_iff ((map_ne_zero _).mpr Dne), mul_comm]
  exact e

/-- **Remark 16.6** as an equivalence: `F_B` satisfies a linear `b`-Mahler equation over `E(z)`, homogeneous or not, if
and only if `Δ ∣ D(Z)` for some `0 ≠ D ∈ K[T]`; the equation can then be taken with constant coefficients `q_j ∈ K`. -/
theorem mahlerEquation_iff (hs : PrimeSet S) (B : L → RowRing S) (den num : L → MvPolynomial S K)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    (Δ : MvPolynomial S K) (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C)
    (unit : constantCoeff Δ = 1) {b : ℕ} (b0 : b ≠ 0) (hb : b.primeFactors ⊆ S)
    (E : Type) [Field E] [Algebra K E] :
    MahlerEquation b E (action hs B) ↔
      ∃ D : Polynomial K, D ≠ 0 ∧ Δ ∣ Polynomial.aeval (baseMonomial S b) D := by
  refine ⟨exists_divisor hs B den num eq red Δ lcm unit b0 hb E, fun ⟨D, D0, h⟩ => ?_⟩
  have rat := rational_of_divisor hs B den num eq red Δ lcm unit b0 hb D h
  obtain ⟨r, hr⟩ := formal_of_rational rat E
  refine ⟨D.natDegree, fun j => Functional.constMap (D.coeff j), r, fun z => ?_, ?_⟩
  · have top := congrFun z (Fin.last D.natDegree)
    rw [Fin.val_last] at top
    exact D0 (Polynomial.leadingCoeff_eq_zero.mp
      ((map_eq_zero (Functional.constMap (K := K) (L := E))).mp top))
  · rw [← hr, baseOperator_eq b D _ (Nat.lt_succ_self _), Finset.sum_range, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.smul_eq_C_mul, map_mul, PrincipalNotation.constants]

/-! ### The example `b = 4`, `Δ = (1 - X_2)²` -/

/-- **Remark 16.6, example**: for `b = 4` one has `Z = X_2²`, and `D = (1 - T)²` gives the multiple
`D(Z) = (1 - X_2²)²` of `Δ = (1 - X_2)²`.
Uses: none. Difference: none. -/
theorem base_four (hs : PrimeSet S) (h2 : 2 ∈ S) :
    baseMonomial S 4 = X ⟨2, h2⟩ ^ 2 ∧
    Polynomial.aeval (baseMonomial S 4) ((1 - Polynomial.X) ^ 2 : Polynomial K) =
      (1 - X ⟨2, h2⟩ ^ 2) ^ 2 ∧
    (1 - X ⟨2, h2⟩ : MvPolynomial S K) ^ 2 ∣ (1 - X ⟨2, h2⟩ ^ 2) ^ 2 := by
  have z : baseMonomial S 4 = X ⟨2, h2⟩ ^ 2 := by
    rw [baseMonomial_eq hs (g := Finsupp.single ⟨2, h2⟩ 2) (by rw [index_single]; norm_num),
      X_pow_eq_monomial]
    rfl
  refine ⟨z, ?_, (1 + X ⟨2, h2⟩) ^ 2, by ring⟩
  rw [map_pow, map_sub, map_one, Polynomial.aeval_X, z]

/-- The relation given by the example: if `Δ = (1 - X_2)²`, then `F - 2 F(z⁴) + F(z¹⁶)` is rational. -/
theorem base_four_rational (hs : PrimeSet S) (h2 : 2 ∈ S) (B : L → RowRing S) (den num : L → MvPolynomial S K)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ (1 - X ⟨2, h2⟩ : MvPolynomial S K) ^ 2 ∣ C) :
    action hs B - (2 : K) • ArticleI.V 4 (action hs B) + ArticleI.V 16 (action hs B) ∈ rational := by
  obtain ⟨-, z, dv⟩ := base_four hs h2
  have unit : constantCoeff ((1 - X ⟨2, h2⟩ : MvPolynomial S K) ^ 2) = 1 := by simp
  have four : (4 : ℕ).primeFactors ⊆ S := by
    rw [show 4 = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two]
    exact Finset.singleton_subset_iff.mpr h2
  have h := rational_of_divisor hs B den num eq red _ lcm unit (b := 4) (by norm_num) four
    ((1 - Polynomial.X) ^ 2) (by rw [z]; exact dv)
  have D : ((1 - Polynomial.X) ^ 2 : Polynomial K) =
      Polynomial.C 1 - Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [map_one, map_ofNat]
    ring
  have deg : ((1 - Polynomial.X) ^ 2 : Polynomial K).natDegree < 3 := by
    rw [D]
    compute_degree!
  rw [baseOperator_eq 4 _ _ deg, D] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at h
  norm_num [Vone] at h
  rw [sub_eq_add_neg]
  exact h

/-! ### The series `G` -/

/-- The support of `D(Z)`, `Z = X^g`, consists of multiples of `g`. -/
theorem support_aeval_base (hs : PrimeSet S) {b : ℕ} {g : Expn S} (hg : index S g = b) (D : Polynomial K)
    {a : Expn S} (ha : a ∈ (Polynomial.aeval (baseMonomial S b) D).support) : ∃ j : ℕ, j • g = a := by
  rw [mem_support_iff, aeval_base hs hg D (Nat.lt_succ_self _), coeff_sum] at ha
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨j, by_contra fun ne => hj ?_⟩
  rw [coeff_smul, PowerBasis.term, coeff_monomial, ite_eq_right ne, smul_zero]

/-- `D(Z) ≠ 0` for `D ≠ 0` and `b ≥ 2`. -/
theorem aeval_base_ne (hs : PrimeSet S) {b : ℕ} {g : Expn S} (hg : index S g = b) (hb : 2 ≤ b) {D : Polynomial K}
    (D0 : D ≠ 0) : Polynomial.aeval (baseMonomial S b) D ≠ 0 := by
  intro z
  have c : (Polynomial.aeval (baseMonomial S b) D).coeff (D.natDegree • g) = 0 := by
    rw [z]
    rfl
  rw [aeval_base hs hg D (Nat.lt_succ_self _), coeff_sum, Finset.sum_eq_single D.natDegree, coeff_smul,
    PowerBasis.term, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one] at c
  · exact D0 (Polynomial.leadingCoeff_eq_zero.mp c)
  · intro j _ ne
    rw [coeff_smul, PowerBasis.term, coeff_monomial, ite_eq_right, smul_zero]
    intro e
    have h := congrArg (index S) e
    rw [index_nsmul, index_nsmul, hg] at h
    exact ne (Nat.pow_right_injective hb h)
  · exact fun h => absurd (Finset.self_mem_range_succ _) h

/-- **Remark 16.6, "the support of `1 - X_2 - X_3` spans a plane"**, for any two different primes of `S`.
Uses: none. Difference: none. -/
theorem support_plane {p q : S} (ne : p ≠ q) :
    Module.finrank ℚ (Submodule.span ℚ
      (Width.vec '' ((1 - X p - X q : MvPolynomial S K).support : Set (Expn S)))) = 2 := by
  let w : Fin 2 → S → ℚ := fun i => Pi.basisFun ℚ S (![p, q] i)
  have li : LinearIndependent ℚ w :=
    (Pi.basisFun ℚ S).linearIndependent.comp ![p, q] (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [ne.symm])
  have vec (r : S) : Width.vec (Finsupp.single r 1) = Pi.basisFun ℚ S r := by
    funext x
    rw [Pi.basisFun_apply, Width.vec]
    by_cases h : x = r
    · rw [h, Finsupp.single_eq_same, Pi.single_eq_same, Nat.cast_one]
    · rw [Finsupp.single_eq_of_ne h, Pi.single_eq_of_ne h, Nat.cast_zero]
  have spp : Finsupp.single p 1 ∈ (1 - X p - X q : MvPolynomial S K).support := by
    rw [mem_support_iff, coeff_sub, coeff_sub, coeff_one, coeff_X, coeff_X, ite_eq_left rfl,
      ite_eq_right (fun e => ne (Finsupp.single_left_injective one_ne_zero e).symm),
      ite_eq_right (fun e => by simpa using DFunLike.congr_fun e p)]
    norm_num
  have spq : Finsupp.single q 1 ∈ (1 - X p - X q : MvPolynomial S K).support := by
    rw [mem_support_iff, coeff_sub, coeff_sub, coeff_one, coeff_X, coeff_X, ite_eq_left rfl,
      ite_eq_right (fun e => ne (Finsupp.single_left_injective one_ne_zero e)),
      ite_eq_right (fun e => by simpa using DFunLike.congr_fun e q)]
    norm_num
  have same : Submodule.span ℚ (Width.vec '' ((1 - X p - X q : MvPolynomial S K).support : Set (Expn S))) =
      Submodule.span ℚ (Set.range w) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, ha, rfl⟩
      by_cases z : a = 0
      · have : Width.vec a = 0 := by
          rw [z]
          funext x
          simp [Width.vec]
        rw [this]
        exact Submodule.zero_mem _
      by_cases hp : Finsupp.single p 1 = a
      · rw [← hp, vec]
        exact Submodule.subset_span ⟨0, rfl⟩
      by_cases hq : Finsupp.single q 1 = a
      · rw [← hq, vec]
        exact Submodule.subset_span ⟨1, rfl⟩
      refine absurd ?_ (mem_support_iff.mp (Finset.mem_coe.mp ha))
      rw [coeff_sub, coeff_sub, coeff_one, coeff_X, coeff_X, ite_eq_right (fun e => z e.symm), ite_eq_right hp,
        ite_eq_right hq, sub_zero, sub_zero]
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨_, spp, vec p⟩
      · exact Submodule.subset_span ⟨_, spq, vec q⟩
  rw [same, finrank_span_eq_card li, Fintype.card_fin]

/-- **Remark 16.6, last assertion**: the series `G` of (pas), `G(0) = 0` and `G(z) = z + G(z²) + G(z³)`, satisfies no
linear `b`-Mahler equation over `E(z)`, homogeneous or not, for any base `b ≥ 2`.
Uses: none. Difference: stronger, `E` is any field containing `K` (the paper has `E = ℂ`). -/
theorem pascal_no_equation {G : Series} (hG : Pascal G) {b : ℕ} (hb : 2 ≤ b) (E : Type) [Field E] [Algebra K E] :
    ¬ MahlerEquation b E G := by
  intro h
  obtain ⟨S, hs, h2, h3, sub⟩ : ∃ S : Alphabet, PrimeSet S ∧ 2 ∈ S ∧ 3 ∈ S ∧ b.primeFactors ⊆ S := by
    refine ⟨{2, 3} ∪ b.primeFactors, fun p hp => ?_, by simp, by simp, Finset.subset_union_right⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.mp hp]
        exact Nat.prime_three
    · exact Nat.prime_of_mem_primeFactors hp
  let p₂ : S := ⟨2, h2⟩
  let p₃ : S := ⟨3, h3⟩
  have ne : p₂ ≠ p₃ := fun e => by
    have := congrArg Subtype.val e
    norm_num [p₂, p₃] at this
  let Q : MvPolynomial S K := 1 - X p₂ - X p₃
  have Q0 : constantCoeff Q = 1 := by simp [Q]
  have Qne : Q ≠ 0 := by
    intro z
    rw [z, map_zero] at Q0
    exact zero_ne_one Q0
  let Λ : Labels := {none}
  have sol : applyOp S Q G = expression S Λ fun _ => 1 := by
    have seed : basisSeed none = PowerSeries.X := by
      ext n
      rw [basisSeed, seed, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      rcases Nat.eq_zero_or_pos n with rfl | pos
      · simp
      · rw [ite_eq_right pos.ne']
        rfl
    rw [opSub, opSub, opOne, opVar, opVar, hG.2, expression, Finset.sum_eq_single ⟨none, Finset.mem_singleton_self _⟩]
    · rw [opOne, seed]
    · exact fun j _ hj => absurd (Subtype.ext (Finset.mem_singleton.mp j.property)) hj
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨B, hB, e⟩ := (PrimitiveSeeds.scalarForm hs Qne (fun _ => 1) G).mp ⟨hG.1, sol⟩
  rw [e] at h
  obtain ⟨D, D0, dv⟩ := exists_divisor hs B (fun _ => Q) (fun _ => 1) (fun j => (hB j).2)
    (fun _ => isRelPrime_one_right) Q
    (fun C => ⟨fun h => h ⟨none, Finset.mem_singleton_self _⟩, fun h _ => h⟩) Q0 (by omega) sub E h
  obtain ⟨g, hg⟩ := indexCovers hs (by omega : 0 < b) sub
  have span := Forms.support_le_of_dvd (aeval_base_ne hs hg hb D0) dv (by rw [Q0]; exact one_ne_zero)
    (W := Submodule.span ℚ {Width.vec g}) fun a ha => by
      obtain ⟨j, rfl⟩ := support_aeval_base hs hg D ha
      refine Submodule.mem_span_singleton.mpr ⟨(j : ℚ), ?_⟩
      funext p
      simp [Width.vec]
  have c₂ : Finsupp.single p₂ 1 ∈ Q.support := by
    rw [mem_support_iff, coeff_sub, coeff_sub, coeff_one, coeff_X, coeff_X, ite_eq_left rfl,
      ite_eq_right (fun e => ne (Finsupp.single_left_injective one_ne_zero e).symm),
      ite_eq_right (fun e => by simpa using DFunLike.congr_fun e p₂)]
    norm_num
  have c₃ : Finsupp.single p₃ 1 ∈ Q.support := by
    rw [mem_support_iff, coeff_sub, coeff_sub, coeff_one, coeff_X, coeff_X, ite_eq_left rfl,
      ite_eq_right (fun e => ne (Finsupp.single_left_injective one_ne_zero e)),
      ite_eq_right (fun e => by simpa using DFunLike.congr_fun e p₃)]
    norm_num
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (span _ c₂)
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (span _ c₃)
  have x₂ := congrFun hx p₂
  have x₃ := congrFun hx p₃
  have y₃ := congrFun hy p₃
  simp only [Width.vec, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne.symm,
    Nat.cast_one, Nat.cast_zero] at x₂ x₃ y₃
  rcases mul_eq_zero.mp x₃ with z | z
  · rw [z, zero_mul] at x₂
    exact zero_ne_one x₂
  · rw [z, mul_zero] at y₃
    exact zero_ne_one y₃

end
end CandidateI.Values
