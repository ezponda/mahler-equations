import CandidateI.TwoForms

/-!
# Proposition `twoforms` of Article I-R9, (iii) ⇒ (i) for arbitrary bases

The printed proof of (iii) ⇒ (i) enlarges the alphabet `S` by the prime factors
of `bb'`. This file does that step and proves (iii) ⇒ (i) for any integers
`b, b' ≥ 1`, with no condition on their prime factors (`dim_of_operator_any`),
and the equivalence (i) ⇔ (iii) exactly as printed, with `b, b' ≥ 2`
(`iff_operator_printed`).

Route. Put `T = S ∪ primes(b) ∪ primes(b')` and write `b = s(β)`, `b' = s(β')`
with `β, β' ∈ ℕ^T`. The operator `Q(V_b, V_{b'})` acts by
`R = Q(X^β, X^{β'}) ∈ K[X_T]` (`TwoForms.twoOp_index`), and `F_B` is also the
series of the widened symbol (`I4Descenso.PrintedRotation.widenOperate`). The
rationality criterion in `T` gives `R · widen(num) = widen(den) · P`. Instead of
comparing least common multiples in `K[X_S]` and `K[X_T]`, we specialize the new
variables: `spec x` sends `X_p ↦ X_p` for `p ∈ S` and `X_q ↦ x_q` otherwise. It is
a retraction of the widening, and for a suitable `x` it does not kill `R`
(`exists_spec_ne_zero`, from `MvPolynomial.funext`). Coprimality in `K[X_S]` gives
`den ∣ spec x R`, and the exponents of `spec x R` are restrictions of exponents
of `R`, hence lie in `ℕ β|_S + ℕ β'|_S` (`support_spec`). The symbol-level step
`Forms.dim_of_twoMonomials` concludes.

The file also proves that renaming along an injective map preserves the
exponent-difference space up to the extension-by-zero isomorphism
(`diffSpace_rename`, `finrank_diffSpace_rename_eq`): condition (1) of
Theorem A does not change when the alphabet is enlarged (Remark
`fourconditions`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset MvPolynomial
open scoped Classical

namespace CandidateI.Enlarge
noncomputable section

section Rename

variable {σ τ F : Type*} [Field F]

/-- Renaming along an injective map sends the exponent-difference space onto its
image under extension by zero. -/
theorem diffSpace_rename {I : Type*} {ι : σ → τ} (hι : Function.Injective ι)
    (P : I → MvPolynomial σ F) :
    Width.diffSpace (fun i => rename ι (P i)) =
      (Width.diffSpace P).map (Function.ExtendByZero.linearMap ℚ ι) := by
  apply le_antisymm
  · show (⨆ i, Width.diffSpan (rename ι (P i))) ≤ _
    refine iSup_le fun i => ?_
    rw [Width.diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    rw [support_rename_of_injective hι, Finset.mem_image] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    rw [Width.vec_mapDomain hι, Width.vec_mapDomain hι, ← map_sub]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_iSup_of_mem i (Submodule.subset_span
        (show Width.vec x - Width.vec y ∈
            {v | ∃ x ∈ (P i).support, ∃ y ∈ (P i).support, v = Width.vec x - Width.vec y}
          from ⟨x, hx, y, hy, rfl⟩)))
  · show (⨆ i, Width.diffSpan (P i)).map _ ≤ ⨆ i, Width.diffSpan (rename ι (P i))
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rw [Width.diffSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem i (Submodule.subset_span ?_)
    refine ⟨Finsupp.mapDomain ι x, ?_, Finsupp.mapDomain ι y, ?_, ?_⟩
    · rw [support_rename_of_injective hι]
      exact Finset.mem_image_of_mem _ hx
    · rw [support_rename_of_injective hι]
      exact Finset.mem_image_of_mem _ hy
    · rw [Width.vec_mapDomain hι, Width.vec_mapDomain hι, map_sub]

theorem extendByZero_injective {ι : σ → τ} (hι : Function.Injective ι) :
    Function.Injective (Function.ExtendByZero.linearMap ℚ ι) := by
  intro g g' e
  funext s
  have h := congrFun e (ι s)
  rw [Function.ExtendByZero.linearMap_apply, Function.ExtendByZero.linearMap_apply,
    hι.extend_apply, hι.extend_apply] at h
  exact h

/-- Remark `fourconditions`: condition (1) of Theorem A does not change when the
alphabet is enlarged (equality of dimensions under an injective renaming). -/
theorem finrank_diffSpace_rename_eq {I : Type*} {ι : σ → τ} (hι : Function.Injective ι)
    (P : I → MvPolynomial σ F) :
    Module.finrank ℚ (Width.diffSpace fun i => rename ι (P i)) =
      Module.finrank ℚ (Width.diffSpace P) := by
  rw [diffSpace_rename hι]
  exact (Submodule.equivMapOfInjective _ (extendByZero_injective hι) _).finrank_eq.symm

end Rename

variable {S T : Alphabet}

/-- Specialization of the variables outside `S`: `X_p ↦ X_p` for `p ∈ S` and
`X_q ↦ x_q` for `q ∉ S`. -/
def spec (x : T → K) : MvPolynomial T K →ₐ[K] MvPolynomial S K :=
  aeval fun p : T => if h : p.val ∈ S then X (⟨p.val, h⟩ : S) else C (x p)

/-- `spec x` is a retraction of the widening. -/
theorem spec_widen (h : S ⊆ T) (x : T → K) (P : MvPolynomial S K) :
    spec x (widen h P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [widen, spec]
  | add P Q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X P p hp =>
    rw [map_mul, map_mul, hp]
    simp [widen, spec, includePrime]

theorem eval_spec (x : T → K) (y : S → K) (F : MvPolynomial T K) :
    eval y (spec (S := S) x F) =
      eval (fun p : T => if h : p.val ∈ S then y ⟨p.val, h⟩ else x p) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [spec]
  | add P Q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X P p hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : p.val ∈ S <;> simp [spec, h]

/-- A nonzero polynomial survives some specialization of the variables outside
`S` (the field `K` is infinite). -/
theorem exists_spec_ne_zero (h : S ⊆ T) {R : MvPolynomial T K} (hR : R ≠ 0) :
    ∃ x : T → K, spec (S := S) x R ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  apply hR
  apply MvPolynomial.funext
  intro z
  have e := eval_spec (S := S) z (fun s => z (includePrime h s)) R
  rw [hall z, map_zero] at e
  have hz : (fun p : T => if h' : p.val ∈ S then z (includePrime h ⟨p.val, h'⟩) else z p) = z := by
    funext p
    by_cases hp : p.val ∈ S
    · simp only [hp, dite_true, includePrime]
    · simp [hp]
  rw [hz] at e
  rw [map_zero]
  exact e.symm

/-- The restriction of an exponent vector on `T` to `S`. -/
def restr (h : S ⊆ T) (e : T →₀ ℕ) : S →₀ ℕ :=
  Finsupp.comapDomain (includePrime h) e (A1.includePrime_injective h).injOn

theorem restr_apply (h : S ⊆ T) (e : T →₀ ℕ) (s : S) : restr h e s = e (includePrime h s) :=
  Finsupp.comapDomain_apply _ _ _ _

theorem restr_zero (h : S ⊆ T) : restr h 0 = 0 := by
  ext s
  simp [restr_apply]

theorem restr_comb (h : S ⊆ T) (m n : ℕ) (β β' : T →₀ ℕ) :
    restr h (m • β + n • β') = m • restr h β + n • restr h β' := by
  ext s
  simp [restr_apply]

theorem restr_single_add_mem (h : S ⊆ T) {a : T} (ha : a.val ∈ S) (b : ℕ) (f : T →₀ ℕ) :
    restr h (Finsupp.single a b + f) = Finsupp.single ⟨a.val, ha⟩ b + restr h f := by
  ext s
  rw [restr_apply, Finsupp.add_apply, Finsupp.add_apply, restr_apply]
  congr 1
  by_cases hs : s = ⟨a.val, ha⟩
  · subst hs
    have e : includePrime h ⟨a.val, ha⟩ = a := Subtype.ext rfl
    rw [e, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · have ne : a ≠ includePrime h s := by
      intro e
      apply hs
      exact Subtype.ext (congrArg Subtype.val e).symm
    rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_right ne, ite_eq_right (fun e => hs e.symm)]

theorem restr_single_add_not_mem (h : S ⊆ T) {a : T} (ha : a.val ∉ S) (b : ℕ) (f : T →₀ ℕ) :
    restr h (Finsupp.single a b + f) = restr h f := by
  ext s
  rw [restr_apply, Finsupp.add_apply, restr_apply]
  have ne : a ≠ includePrime h s := by
    intro e
    apply ha
    rw [e]
    exact s.property
  rw [Finsupp.single_apply, ite_eq_right ne, zero_add]

/-- `spec x` sends a monomial to a monomial whose exponent is the restriction. -/
theorem spec_monomial (h : S ⊆ T) (x : T → K) (e : T →₀ ℕ) :
    ∀ c : K, ∃ c' : K, spec (S := S) x (monomial e c) = monomial (restr h e) c' := by
  induction e using Finsupp.induction with
  | zero =>
    intro c
    refine ⟨c, ?_⟩
    rw [restr_zero, ← C_apply]
    simp [spec]
  | single_add a b f _ _ ih =>
    intro c
    obtain ⟨c', hc'⟩ := ih c
    have split : (monomial (Finsupp.single a b + f) c : MvPolynomial T K) =
        X a ^ b * monomial f c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [split, map_mul, hc', map_pow]
    by_cases ha : a.val ∈ S
    · refine ⟨c', ?_⟩
      rw [restr_single_add_mem h ha]
      simp only [spec, aeval_X, ha, dite_true]
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    · refine ⟨x a ^ b * c', ?_⟩
      rw [restr_single_add_not_mem h ha]
      simp only [spec, aeval_X, ha, dite_false]
      rw [← C_pow, C_mul_monomial]

/-- The exponents of `spec x F` are restrictions of exponents of `F`. -/
theorem support_spec (h : S ⊆ T) (x : T → K) (F : MvPolynomial T K) :
    ∀ a ∈ (spec (S := S) x F).support, ∃ e ∈ F.support, a = restr h e := by
  intro a ha
  rw [F.as_sum, map_sum] at ha
  obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨c', hc'⟩ := spec_monomial h x e (F.coeff e)
  rw [hc'] at hae
  exact ⟨e, he, Finset.mem_singleton.mp (support_monomial_subset hae)⟩

/-- **Proposition `twoforms`, (iii) ⇒ (i)**, for arbitrary integers `b, b' ≥ 1`
(the printed statement asks `b, b' ≥ 2`). The entries of the symbols are given
with reduced presentations `den · A = num`, `den(0) ≠ 0` (Lemma `seed`), and `Δ`
is a least common multiple of the denominators (only its minimality and
`Δ(0) ≠ 0` are used). If the operator `Q(V_b, V_{b'})` is nonzero and takes
every `F_{B_i}` to `K(z)`, then `dim_ℚ span supp Δ ≤ 2`. No hypothesis on the
prime factors of `b` and `b'`. -/
theorem dim_of_operator_any {I : Type} {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    {Δ : MvPolynomial S K} (hΔ : constantCoeff Δ ≠ 0)
    (min : ∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M)
    {b b' : ℕ} (hb : 0 < b) (hb' : 0 < b') (Q : MvPolynomial (Fin 2) K)
    (hQ : TwoForms.twoOp b b' Q ≠ 0)
    (rat : ∀ i, TwoForms.twoOp b b' Q (I4Base.Operators.action hs (A i)) ∈ rational) :
    BetaI.Bridge.dim Δ.support ≤ 2 := by
  let T : Alphabet := S ∪ (b.primeFactors ∪ b'.primeFactors)
  have hpf : PrimeSet (b.primeFactors ∪ b'.primeFactors) := fun p hp => by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Nat.mem_primeFactors.mp hp).1
    · exact (Nat.mem_primeFactors.mp hp).1
  have ht : PrimeSet T := primeUnion hs hpf
  have incl : S ⊆ T := Finset.subset_union_left
  obtain ⟨β, hβ⟩ := indexCovers ht hb
    (fun p hp => Finset.mem_union_right _ (Finset.mem_union_left _ hp))
  obtain ⟨β', hβ'⟩ := indexCovers ht hb'
    (fun p hp => Finset.mem_union_right _ (Finset.mem_union_right _ hp))
  let R : MvPolynomial T K := aeval (Algebraic.pairMon (k := K) β β') Q
  have op : TwoForms.twoOp b b' Q = applyOp T R := by
    funext f
    rw [← hβ, ← hβ']
    exact TwoForms.twoOp_index β β' Q f
  have hR : R ≠ 0 := by
    intro e
    apply hQ
    rw [op]
    funext f
    change applyOp T R f = 0
    rw [e]
    exact opZero f
  -- the widened symbols and their presentations
  let W : I → L → RowRing T := fun i j => I4Descenso.PrintedRotation.widenSymbol incl (A i j)
  have reg (i : I) (j : L) : RegularOperator S (A i j) := by
    simpa using TwoForms.regular_mul (eq i j) (h0 i j) 1
  have act (i : I) : I4Base.Operators.action ht (W i) = I4Base.Operators.action hs (A i) := by
    unfold I4Base.Operators.action
    refine Finset.sum_congr rfl fun j _ => ?_
    exact I4Descenso.PrintedRotation.widenOperate hs ht incl (reg i j) (basisZero _)
  have eqT (i : I) (j : L) :
      ((widen incl (den i j) : MvPolynomial T K) : RowRing T) * W i j =
        ((widen incl (num i j) : MvPolynomial T K) : RowRing T) := by
    simp only [W, I4Descenso.PrintedRotation.widenSymbol, widen]
    rw [← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe, ← map_mul, eq i j]
  have h0T (i : I) (j : L) : constantCoeff (widen incl (den i j)) ≠ 0 := by
    simpa only [widen, MvPolynomial.constantCoeff_rename] using h0 i j
  -- the rationality criterion in `T`
  have clearT (i : I) (j : L) :
      ∃ P : MvPolynomial T K, (P : RowRing T) = (R : RowRing T) * W i j := by
    have hi := rat i
    rw [op, ← act i, TwoForms.applyOp_action ht] at hi
    have crit := (I4Base.Operators.actionCriterion ht
      (fun _ : Unit => fun j => (R : RowRing T) * W i j)
      (fun _ j => TwoForms.regular_mul (eqT i j) (h0T i j) R) (fun _ => 1)).mp
      (by simpa using hi) j
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at crit
    exact I4Base.Operators.mem_polynomialRows.mp crit
  have idT (i : I) (j : L) : ∃ P : MvPolynomial T K,
      R * widen incl (num i j) = widen incl (den i j) * P := by
    obtain ⟨P, hP⟩ := clearT i j
    refine ⟨P, MvPolynomial.coe_injective T K ?_⟩
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eqT i j, hP]
    ring
  -- specialization of the new variables
  obtain ⟨x, hx⟩ := exists_spec_ne_zero incl hR
  have dvd (i : I) (j : L) : den i j ∣ spec (S := S) x R := by
    obtain ⟨P, hP⟩ := idT i j
    have e := congrArg (spec (S := S) x) hP
    rw [map_mul, map_mul, spec_widen, spec_widen] at e
    exact (red i j).dvd_of_dvd_mul_right ⟨spec x P, e⟩
  have two : ∀ a ∈ (spec (S := S) x R).support,
      ∃ m n : ℕ, a = m • restr incl β + n • restr incl β' := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := support_spec incl x R a ha
    obtain ⟨m, n, rfl⟩ := Algebraic.support_aeval_pair β β' Q e he
    exact ⟨m, n, restr_comb incl m n β β'⟩
  exact Forms.dim_of_twoMonomials A den num eq red hΔ min (spec x R) hx
    (restr incl β) (restr incl β') two
    (fun i j => BetaI.Symbols.clear_of_dvd (eq i j) (dvd i j))

/-- **Proposition `twoforms`, (i) ⇔ (iii)**, as printed: for a list in normal form
with reduced presentations of its entries and `Δ` the normalized least common
multiple of the reduced denominators, `dim_ℚ span supp Δ ≤ 2` holds if and only if
there are integers `b, b' ≥ 2` and `Q ∈ K[Y, Y']` such that the operator
`Q(V_b, V_{b'})` is nonzero and `Q(V_b, V_{b'}) F_{B_i} ∈ K(z)` for every `i`. -/
theorem iff_operator_printed {I : Type} {L : Labels} (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    {Δ : MvPolynomial S K} (unit : constantCoeff Δ = 1) (div : ∀ i j, den i j ∣ Δ)
    (min : ∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M) :
    BetaI.Bridge.dim Δ.support ≤ 2 ↔
      ∃ b b' : ℕ, 2 ≤ b ∧ 2 ≤ b' ∧ ∃ Q : MvPolynomial (Fin 2) K,
        TwoForms.twoOp b b' Q ≠ 0 ∧
        ∀ i, TwoForms.twoOp b b' Q (I4Base.Operators.action hs (A i)) ∈ rational := by
  have hΔ0 : constantCoeff Δ ≠ 0 := by rw [unit]; exact one_ne_zero
  constructor
  · intro hd
    have hΔ : Δ ≠ 0 := fun e => hΔ0 (by rw [e, map_zero])
    obtain ⟨b, b', hb, hb', Q, hX, hall⟩ := TwoForms.operator_of_dim hs A den num eq hΔ div hd
    refine ⟨b, b', hb, hb', Q, fun e => hX ?_, fun i => TwoForms.rational_of_allowed (hall i)⟩
    rw [e]
    rfl
  · rintro ⟨b, b', hb, hb', Q, hQ, rat⟩
    exact dim_of_operator_any hs A den num eq red h0 hΔ0 min (by omega) (by omega) Q hQ rat

end
end CandidateI.Enlarge
