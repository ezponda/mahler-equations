import CandidateI.Forms
import CandidateI.Algebraic

/-!
# Proposition `twoforms` of Article I-R9, part (iii), at the level of operators

Condition (iii) of Proposition `twoforms` asks for integers `b, b' ≥ 2` and
`Q ∈ K[Y, Y']` such that the operator `Q(V_b, V_{b'})` is nonzero and takes every
`F_{B_i}` to `K(z)`. This file defines that operator (`twoOp`) on `K[[z]]` and
proves

* `twoOp_index`: for `b = s(a₁)`, `b' = s(a₂)` (`s = index S`) the operator
  `Q(V_b, V_{b'})` is the polynomial operator `R(V)` of
  `R = Q(X^{a₁}, X^{a₂}) ∈ K[X_S]`;
* `operator_of_dim`: **(i) ⇒ (iii)** as printed: from
  `dim span supp Δ ≤ 2` for a common multiple `Δ` of the denominators, integers
  `b, b' ≥ 2` and `Q` with `Q(V_b, V_{b'}) z ≠ 0` and
  `Q(V_b, V_{b'}) F_{B_i}` an admissible right-hand side (a finite sum of dilated
  seeds), in particular rational;
* `dim_of_operator`: **(iii) ⇒ (i)** when `b` and `b'` have their prime factors
  in `S` (the printed proof first enlarges `S` by the prime factors of `bb'`;
  that enlargement is not formalized here);
* `iff_operator`: the equivalence (i) ⇔ (iii) with `b, b'` products of primes
  of `S`.

The rationality criterion used in (iii) ⇒ (i) is the historical
`I4Base.Operators.actionCriterion` (Lemma `ratcriterion`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Finset MvPolynomial
open scoped Classical

namespace CandidateI.TwoForms
noncomputable section

variable {S : Alphabet}

/-- The operator `Q(V_b, V_{b'}) = Σ_c q_c V_b^{c₀} V_{b'}^{c₁}` on `K[[z]]`, for
`Q = Σ_c q_c Y^{c₀} Y'^{c₁}`; `V_b^{c₀} V_{b'}^{c₁} = V_{b^{c₀} b'^{c₁}}`
(`V_iterate`, `twoOp_eq_iterate`). -/
def twoOp (b b' : ℕ) (Q : MvPolynomial (Fin 2) K) (f : Series) : Series :=
  ∑ c ∈ Q.support, Q.coeff c • V (b ^ c 0 * b' ^ c 1) f

theorem V_iterate {b : ℕ} (hb : b ≠ 0) (n : ℕ) (f : Series) : (V b)^[n] f = V (b ^ n) f := by
  induction n generalizing f with
  | zero => simp [Vone]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Vcompose (pow_ne_zero n hb) hb, pow_succ]

/-- `Q(V_b, V_{b'})` is the sum of the composites `q_c V_b^{c₀} V_{b'}^{c₁}`. -/
theorem twoOp_eq_iterate {b b' : ℕ} (hb : b ≠ 0) (hb' : b' ≠ 0) (Q : MvPolynomial (Fin 2) K)
    (f : Series) :
    twoOp b b' Q f = ∑ c ∈ Q.support, Q.coeff c • (V b)^[c 0] ((V b')^[c 1] f) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [V_iterate hb', V_iterate hb, Vcompose (pow_ne_zero _ hb) (pow_ne_zero _ hb')]

theorem twoOp_eq_sum (b b' : ℕ) {Q : MvPolynomial (Fin 2) K} {t : Finset (Fin 2 →₀ ℕ)}
    (h : Q.support ⊆ t) (f : Series) :
    twoOp b b' Q f = ∑ c ∈ t, Q.coeff c • V (b ^ c 0 * b' ^ c 1) f :=
  Finset.sum_subset h fun c _ hc => by rw [notMem_support_iff.mp hc, zero_smul]

theorem twoOp_add (b b' : ℕ) (P Q : MvPolynomial (Fin 2) K) (f : Series) :
    twoOp b b' (P + Q) f = twoOp b b' P f + twoOp b b' Q f := by
  rw [twoOp_eq_sum b b' (support_add (p := P) (q := Q)) f,
    twoOp_eq_sum b b' (Finset.subset_union_left (s₂ := Q.support)) f,
    twoOp_eq_sum b b' (Finset.subset_union_right (s₁ := P.support)) f]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem twoOp_monomial (b b' : ℕ) (c : Fin 2 →₀ ℕ) (x : K) (f : Series) :
    twoOp b b' (monomial c x) f = x • V (b ^ c 0 * b' ^ c 1) f := by
  by_cases hx : x = 0
  · simp [twoOp, hx]
  · simp [twoOp, support_monomial, hx, coeff_monomial]

theorem twoOp_one (b b' : ℕ) (f : Series) : twoOp b b' 1 f = f := by
  rw [← C_1, C_apply, twoOp_monomial]
  simp [Vone]

theorem applyOp_monomial (e : Expn S) (x : K) (f : Series) :
    applyOp S (monomial e x) f = x • V (index S e) f := by
  by_cases hx : x = 0
  · simp [applyOp, hx]
  · simp [applyOp, support_monomial, hx, coeff_monomial]

theorem index_nsmul (u : Expn S) (n : ℕ) : index S (n • u) = index S u ^ n := by
  induction n with
  | zero => simp [index]
  | succ n ih => rw [succ_nsmul, indexAdd, ih, pow_succ]

/-- **The bridge.** For `b = s(a₁)` and `b' = s(a₂)`, the operator `Q(V_b, V_{b'})`
is `R(V)` for `R = Q(X^{a₁}, X^{a₂})`, on every series. -/
theorem twoOp_index (a₁ a₂ : Expn S) (Q : MvPolynomial (Fin 2) K) (f : Series) :
    twoOp (index S a₁) (index S a₂) Q f =
      applyOp S (aeval (Algebraic.pairMon (k := K) a₁ a₂) Q) f := by
  refine MvPolynomial.induction_on' Q (fun c x => ?_) (fun P Q hP hQ => ?_)
  · rw [twoOp_monomial, Algebraic.aeval_monomial_pair, applyOp_monomial, indexAdd,
      index_nsmul, index_nsmul]
  · rw [twoOp_add, map_add, opAdd, hP, hQ]

/-- A nonzero polynomial operator does not vanish on `z`: distinct exponents give
distinct dilations. -/
theorem applyOp_X_ne_zero (hs : PrimeSet S) {R : MvPolynomial S K} (hR : R ≠ 0) :
    applyOp S R PowerSeries.X ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := support_nonempty.mpr hR
  have key : PowerSeries.coeff (index S a₀) (applyOp S R PowerSeries.X) = R.coeff a₀ := by
    rw [applyOp, map_sum, Finset.sum_eq_single a₀]
    · rw [map_smul, VX (indexPos hs a₀).ne', Polynomial.coe_pow, Polynomial.coe_X,
        PowerSeries.coeff_X_pow]
      simp
    · intro a _ ne
      have hne : index S a₀ ≠ index S a := fun e => ne (indexInj hs e).symm
      rw [map_smul, VX (indexPos hs a).ne', Polynomial.coe_pow, Polynomial.coe_X,
        PowerSeries.coeff_X_pow]
      simp [hne]
    · exact fun h => absurd ha₀ h
  intro e
  rw [e, map_zero] at key
  exact mem_support_iff.mp ha₀ key.symm

theorem two_le_index (hs : PrimeSet S) {a : Expn S} (h : a ≠ 0) : 2 ≤ index S a := by
  have pos := indexPos hs a
  have ne : index S a ≠ 1 := fun e => h (indexInj hs (e.trans (by simp [index])))
  omega

/-- A polynomial operator applied to `F_B` is `F_{RB}`. -/
theorem applyOp_action {L : Labels} (hs : PrimeSet S) (P : MvPolynomial S K) (B : L → RowRing S) :
    applyOp S P (I4Base.Operators.action hs B) =
      I4Base.Operators.action hs (fun j => (P : RowRing S) * B j) := by
  obtain ⟨m, hm⟩ := opLinear hs P
  rw [← hm, I4Base.Operators.action, I4Base.Operators.action, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm, operateRow_polynomial_mul]

/-- A polynomial multiple of an entry with a presentation `d B = n`, `d(0) ≠ 0`,
is a regular operator fraction. -/
theorem regular_mul {B : RowRing S} {d n : MvPolynomial S K} (eq : (d : RowRing S) * B = n)
    (h0 : constantCoeff d ≠ 0) (R : MvPolynomial S K) :
    RegularOperator S ((R : RowRing S) * B) := by
  refine ⟨C (constantCoeff d)⁻¹ * (R * n), C (constantCoeff d)⁻¹ * d, ?_, ?_⟩
  · rw [map_mul, constantCoeff_C, inv_mul_cancel₀ h0]
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eq]
    ring

theorem rational_of_allowed {R : Series} (h : AllowedRHS R) : R ∈ rational := by
  obtain ⟨_, N, D, rep, _⟩ := h
  exact ⟨N, D, rep⟩

/-- Clearing by a multiple `R` of every denominator makes `R(V) F_B` admissible. -/
theorem allowed_of_dvd {I : Type} {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    {R : MvPolynomial S K} (div : ∀ i j, den i j ∣ R) (i : I) :
    AllowedRHS (applyOp S R (I4Base.Operators.action hs (A i))) := by
  choose N hN using fun j => BetaI.Symbols.clear_of_dvd (eq i j) (div i j)
  rw [I4Base.Operators.action_clear hs (A i) R N hN]
  exact expressionAllowed hs N

/-- **Proposition `twoforms`, (i) ⇒ (iii)**, as printed. Let `Δ ≠ 0` be a common
multiple of the denominators of all entries (for instance their normalized least
common multiple) with `dim_ℚ span supp Δ ≤ 2`. Then there are integers
`b, b' ≥ 2` and `Q ∈ K[Y, Y']` such that `Q(V_b, V_{b'})` does not vanish on `z`
and every `Q(V_b, V_{b'}) F_{B_i}` is an admissible right-hand side (in
particular it lies in `K(z)`, `rational_of_allowed`). -/
theorem operator_of_dim {I : Type} {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    {Δ : MvPolynomial S K} (hΔ : Δ ≠ 0) (div : ∀ i j, den i j ∣ Δ)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Δ.support : Set (Expn S)))) ≤ 2) :
    ∃ b b' : ℕ, 2 ≤ b ∧ 2 ≤ b' ∧ ∃ Q : MvPolynomial (Fin 2) K,
      twoOp b b' Q PowerSeries.X ≠ 0 ∧
      ∀ i, AllowedRHS (twoOp b b' Q (I4Base.Operators.action hs (A i))) := by
  obtain ⟨a₁, a₂, Q, hR, hdvd, hcase⟩ := Algebraic.twoMonomial_multiple (k := K) hΔ hd
  have allowed := allowed_of_dvd hs A den num eq (fun i j => (div i j).trans hdvd)
  rcases hcase with ⟨-, -, n₁, n₂⟩ | rfl
  · refine ⟨index S a₁, index S a₂, two_le_index hs n₁, two_le_index hs n₂, Q, ?_, ?_⟩
    · rw [twoOp_index]
      exact applyOp_X_ne_zero hs hR
    · intro i
      rw [twoOp_index]
      exact allowed i
  · refine ⟨2, 2, le_rfl, le_rfl, 1, ?_, ?_⟩
    · rw [twoOp_one]
      exact PowerSeries.X_ne_zero
    · intro i
      have := allowed i
      rw [map_one, opOne] at this
      rw [twoOp_one]
      exact this

/-- **Proposition `twoforms`, (iii) ⇒ (i)**, for `b = s(β)` and `b' = s(β')` with
`β, β' ∈ ℕ^S`, that is, when the prime factors of `bb'` lie in `S`. The entries
are given with reduced presentations `den · A = num`, `den(0) ≠ 0` (Lemma `seed`),
and `Δ` is a least common multiple of the denominators (only its minimality is
used). The printed proof first enlarges `S` by the prime factors of `bb'`; that
step is not formalized here. -/
theorem dim_of_operator {I : Type} {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    {Δ : MvPolynomial S K} (hΔ : constantCoeff Δ ≠ 0)
    (min : ∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M)
    (β β' : Expn S) (Q : MvPolynomial (Fin 2) K)
    (hQ : twoOp (index S β) (index S β') Q ≠ 0)
    (rat : ∀ i, twoOp (index S β) (index S β') Q (I4Base.Operators.action hs (A i)) ∈ rational) :
    BetaI.Bridge.dim Δ.support ≤ 2 := by
  have op : twoOp (index S β) (index S β') Q =
      applyOp S (aeval (Algebraic.pairMon (k := K) β β') Q) :=
    funext (twoOp_index β β' Q)
  have hR : aeval (Algebraic.pairMon (k := K) β β') Q ≠ 0 := by
    intro e
    apply hQ
    rw [op, e]
    funext f
    exact opZero f
  refine Forms.dim_of_twoMonomials A den num eq red hΔ min _ hR β β'
    (Algebraic.support_aeval_pair β β' Q) fun i j => ?_
  have hi := rat i
  rw [op, applyOp_action] at hi
  have crit := (I4Base.Operators.actionCriterion hs
    (fun _ : Unit => fun j => ((aeval (Algebraic.pairMon (k := K) β β') Q : MvPolynomial S K) :
      RowRing S) * A i j)
    (fun _ j => regular_mul (eq i j) (h0 i j) _) (fun _ => 1)).mp (by simpa using hi) j
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at crit
  obtain ⟨P, hP⟩ := I4Base.Operators.mem_polynomialRows.mp crit
  exact ⟨P, hP.symm⟩

/-- **Proposition `twoforms`, (i) ⇔ (iii)**, with `b, b'` products of primes of
`S`: for a list in normal form with reduced presentations and `Δ` the normalized
least common multiple of the denominators, `dim span supp Δ ≤ 2` holds if and only
if some nonzero operator `Q(V_{s(β)}, V_{s(β')})` takes every `F_{B_i}` to
`K(z)`. -/
theorem iff_operator {I : Type} {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    {Δ : MvPolynomial S K} (unit : constantCoeff Δ = 1) (div : ∀ i j, den i j ∣ Δ)
    (min : ∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M) :
    BetaI.Bridge.dim Δ.support ≤ 2 ↔
      ∃ β β' : Expn S, ∃ Q : MvPolynomial (Fin 2) K,
        twoOp (index S β) (index S β') Q ≠ 0 ∧
        ∀ i, twoOp (index S β) (index S β') Q (I4Base.Operators.action hs (A i)) ∈ rational := by
  have hΔ0 : constantCoeff Δ ≠ 0 := by rw [unit]; exact one_ne_zero
  constructor
  · intro hd
    have hΔ : Δ ≠ 0 := fun e => hΔ0 (by rw [e, map_zero])
    obtain ⟨a₁, a₂, Q, hR, hdvd, -⟩ := Algebraic.twoMonomial_multiple (k := K) hΔ hd
    refine ⟨a₁, a₂, Q, fun e => applyOp_X_ne_zero hs hR ?_, fun i => ?_⟩
    · rw [← twoOp_index, e]
      rfl
    · rw [twoOp_index]
      exact rational_of_allowed
        (allowed_of_dvd hs A den num eq (fun i j => (div i j).trans hdvd) i)
  · rintro ⟨β, β', Q, hQ, rat⟩
    exact dim_of_operator hs A den num eq red h0 hΔ0 min β β' Q hQ rat

end
end CandidateI.TwoForms
