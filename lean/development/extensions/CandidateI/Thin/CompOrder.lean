import ArticleOne.I4ContactoOrder
import Exact.Translate

/-!
# The order bound of Lemma `thincomp`(iii) from Theorem `fixedorder`

Article I-R9, proof of Lemma `thincomp`(iii) (`paper/thin.tex`): a nontrivial combination `Φ`
of the series `z^j ∏_{i ∈ u} g°_i` (tails `g° = g − τ` of a tuple `g`) is `P(z, g°)` for a
nonzero polynomial `P` of `z`-degree `≤ H` and degree `≤ d'` in the other variables. Clearing the
common denominator `D` of the prefixes `τ = N/D` gives `Q` with `Q(z, g) = D^{d'} Φ`, `Q ≠ 0`,
`z`-degree `≤ H + m d'` (`m` bounds the degrees of `D` and `N`). Theorem `fixedorder`
(`I4Contacto.fixedorder`, stable layer, status EQUIVALENT in the map) then gives
`ord₀ Φ ≤ ord₀ (D^{d'} Φ) ≤ C (H + m d' + 1)`.

Reused from the stable layer (`Exact.Translate`, `Exact.Undo`, `Exact.Degrees`): `formalInputs`,
`translatedX`, `undo`, `undoX`, `undoInZ`, `intoField`, `intoFieldInjective`, `intoFieldUnit`,
`translatedDegrees`, `seriesInZ`, the `degrees*` lemmas, and the extraction of a nonzero
coefficient of the product as in `truncatedOfOrder`. The stable `clearOffer` is stated for the
integer candidates (`Offer`) only; `clear_eval`, `clear_undo` are its analogue for an arbitrary
combination of monomials `z^j ∏_{i∈u} Y_i`.

The input of `fixedorder` is `TupleInput S g`: every entry of `g` is a solution over `S`
(`SolutionOn`) and the classes of the entries modulo rational functions are independent.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open MvPolynomial ArticleI

noncomputable section

/-- The input of Theorem `fixedorder` for a tuple `g`: the entries are solutions over `S` and
their classes modulo rational functions are linearly independent. -/
def TupleInput (S : Alphabet) {I : Type} (g : I → Series) : Prop :=
  (∀ i, SolutionOn S (g i)) ∧ LinearIndependent K (cl ∘ g)

variable {I : Type}

/-- `∏_{i∈u} (D Y_i − N_i)`. -/
def txProd (D : Polynomial K) (N : I → Polynomial K) (u : Multiset I) : Form I :=
  (u.map fun i => translatedX D N i).prod

/-- `∏_{i∈u} Y_i`. -/
def xvProd (u : Multiset I) : Form I :=
  (u.map fun i => (X (some i) : Form I)).prod

theorem eval_translatedX (f τ : I → Series) {D : Polynomial K} {N : I → Polynomial K}
    (frac : ∀ i, (D : Series) * τ i = (N i : Series)) (i : I) :
    aeval (formalInputs f (fun _ => 0)) (translatedX D N i) = (D : Series) * (f i - τ i) := by
  rw [translatedX, map_add, map_mul, seriesInZ, seriesInZ, aeval_X, formalInputs, sub_zero,
    Polynomial.coe_neg, ← frac i]
  ring

theorem eval_txProd (f τ : I → Series) {D : Polynomial K} {N : I → Polynomial K}
    (frac : ∀ i, (D : Series) * τ i = (N i : Series)) (u : Multiset I) :
    aeval (formalInputs f (fun _ => 0)) (txProd D N u) =
      (D : Series) ^ Multiset.card u * (u.map fun i => f i - τ i).prod := by
  induction u using Multiset.induction_on with
  | empty => simp [txProd]
  | cons a u ih =>
    simp only [txProd, Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.card_cons]
      at ih ⊢
    rw [ih, eval_translatedX f τ frac, pow_succ]
    ring

theorem undo_txProd {D : Polynomial K} (N : I → Polynomial K) (hd : D.eval 0 ≠ 0)
    (u : Multiset I) :
    undo D N (txProd D N u) = intoField I (inZ I D ^ Multiset.card u * xvProd u) := by
  induction u using Multiset.induction_on with
  | empty => simp [txProd, xvProd]
  | cons a u ih =>
    simp only [txProd, xvProd, Multiset.map_cons, Multiset.prod_cons, map_mul,
      Multiset.card_cons] at ih ⊢
    rw [ih, undoX N hd a]
    simp only [map_mul, map_pow]
    ring

theorem undo_C {D : Polynomial K} (N : I → Polynomial K) (c : K) :
    undo D N (C c) = intoField I (C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]

theorem undo_Xnone {D : Polynomial K} (N : I → Polynomial K) :
    undo D N (X none) = intoField I (X none) := by
  simp [undo]

theorem degrees_txProd {D : Polynomial K} {N : I → Polynomial K} {m : ℕ}
    (hd : D.natDegree ≤ m) (hn : ∀ i, (N i).natDegree ≤ m) (u : Multiset I) :
    Degrees (m * Multiset.card u) (Multiset.card u) (txProd D N u) := by
  induction u using Multiset.induction_on with
  | empty =>
    simp only [txProd, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, mul_zero]
    rw [← map_one (C (σ := Option I) (R := K))]
    exact degreesConst _
  | cons a u ih =>
    simp only [txProd, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact degreesRaise (degreesMul (translatedDegrees hd hn a) ih) (by rw [mul_add_one]; omega)
      (by omega)

/-! ### Exponents of the monomials `z^j ∏_{i∈u} Y_i` -/

/-- The exponent of `z^j ∏_{i∈u} Y_i`. -/
def expo (j : ℕ) (u : Multiset I) : Option I →₀ ℕ :=
  Finsupp.single none j + (u.map fun i => Finsupp.single (some i) 1).sum

theorem expo_cons (j : ℕ) (a : I) (u : Multiset I) :
    expo j (a ::ₘ u) = Finsupp.single (some a) 1 + expo j u := by
  simp only [expo, Multiset.map_cons, Multiset.sum_cons]
  abel

theorem expo_none (j : ℕ) (u : Multiset I) : expo j u none = j := by
  induction u using Multiset.induction_on with
  | empty => simp [expo]
  | cons a u ih =>
    rw [expo_cons, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (Option.some_ne_none a).symm,
      zero_add]

theorem expo_some [DecidableEq I] (j : ℕ) (u : Multiset I) (x : I) :
    expo j u (some x) = u.count x := by
  induction u using Multiset.induction_on with
  | empty => simp [expo]
  | cons a u ih =>
    rw [expo_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : x = a
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

theorem expo_inj {j j' : ℕ} {u u' : Multiset I} (h : expo j u = expo j' u') :
    j = j' ∧ u = u' := by
  classical
  refine ⟨by rw [← expo_none j u, h, expo_none], Multiset.ext' fun x => ?_⟩
  rw [← expo_some j u x, h, expo_some]

theorem monoP_eq (j : ℕ) (u : Multiset I) :
    (X none : Form I) ^ j * xvProd u = monomial (expo j u) 1 := by
  induction u using Multiset.induction_on with
  | empty => simp [xvProd, expo, X_pow_eq_monomial]
  | cons a u ih =>
    have h1 : (X none : Form I) ^ j * xvProd (a ::ₘ u) = X (some a) * (X none ^ j * xvProd u) := by
      simp only [xvProd, Multiset.map_cons, Multiset.prod_cons]; ring
    rw [h1, ih, expo_cons, X, monomial_mul_monomial, one_mul]

/-! ### The cleared polynomial -/

variable {M : Type} [Fintype M]

/-- `P = Σ_x c_x z^{j_x} ∏_{i ∈ u_x} Y_i`. -/
def polyP (jm : M → ℕ) (um : M → Multiset I) (c : M → K) : Form I :=
  ∑ x, C (c x) * ((X none : Form I) ^ jm x * xvProd (um x))

/-- `Q = Σ_x c_x z^{j_x} D(z)^{d' − |u_x|} ∏_{i∈u_x} (D Y_i − N_i)`. -/
def polyQ (D : Polynomial K) (N : I → Polynomial K) (d' : ℕ) (jm : M → ℕ) (um : M → Multiset I)
    (c : M → K) : Form I :=
  ∑ x, C (c x) * (X none : Form I) ^ jm x * inZ I D ^ (d' - Multiset.card (um x)) *
    txProd D N (um x)

theorem polyP_ne_zero {jm : M → ℕ} {um : M → Multiset I}
    (hinj : Function.Injective fun x => (jm x, um x)) {c : M → K} (hc : c ≠ 0) :
    polyP jm um c ≠ 0 := by
  classical
  obtain ⟨x0, hx0⟩ := Function.ne_iff.mp hc
  have hcoef : (polyP jm um c).coeff (expo (jm x0) (um x0)) = c x0 := by
    rw [polyP, MvPolynomial.coeff_sum, Finset.sum_eq_single x0]
    · rw [monoP_eq, C_mul_monomial, coeff_monomial, mul_one, ite_eq_left rfl]
    · intro x _ hx
      rw [monoP_eq, C_mul_monomial, coeff_monomial]
      refine ite_eq_right fun he => absurd (hinj ?_) hx
      obtain ⟨h1, h2⟩ := expo_inj he
      simp only [h1, h2]
    · intro hx; exact absurd (Finset.mem_univ x0) hx
  intro h0
  rw [h0] at hcoef
  exact hx0 (hcoef.symm.trans (by simp))

theorem clear_eval (f τ : I → Series) {D : Polynomial K} {N : I → Polynomial K}
    (frac : ∀ i, (D : Series) * τ i = (N i : Series)) {d' : ℕ} (jm : M → ℕ)
    (um : M → Multiset I) (hu : ∀ x, Multiset.card (um x) ≤ d') (c : M → K) :
    aeval (formalInputs f (fun _ => 0)) (polyQ D N d' jm um c) =
      (D : Series) ^ d' *
        ∑ x, c x • (PowerSeries.X ^ jm x * ((um x).map fun i => f i - τ i).prod) := by
  rw [polyQ, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, map_pow, aeval_C, aeval_X, seriesInZ, eval_txProd f τ frac,
    Algebra.smul_def, formalInputs]
  rw [← pow_sub_mul_pow (D : Series) (hu x)]
  ring

theorem clear_undo {D : Polynomial K} (N : I → Polynomial K) (hd : D.eval 0 ≠ 0) {d' : ℕ}
    (jm : M → ℕ) (um : M → Multiset I) (hu : ∀ x, Multiset.card (um x) ≤ d') (c : M → K) :
    undo D N (polyQ D N d' jm um c) = intoField I (inZ I D ^ d' * polyP jm um c) := by
  rw [polyQ, polyP, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, map_pow, undo_C, undo_Xnone, undoInZ, undo_txProd N hd]
  rw [← pow_sub_mul_pow (intoField I (inZ I D)) (hu x)]
  ring

theorem polyQ_ne_zero {D : Polynomial K} (N : I → Polynomial K) (hd : D.eval 0 ≠ 0) {d' : ℕ}
    {jm : M → ℕ} {um : M → Multiset I} (hinj : Function.Injective fun x => (jm x, um x))
    (hu : ∀ x, Multiset.card (um x) ≤ d') {c : M → K} (hc : c ≠ 0) :
    polyQ D N d' jm um c ≠ 0 := by
  intro h0
  have h := clear_undo N hd jm um hu c
  rw [h0, map_zero] at h
  have h' : inZ I D ^ d' * polyP jm um c = 0 :=
    intoFieldInjective (h.symm.trans (map_zero _).symm)
  have hD : inZ I D ≠ 0 := fun hz => intoFieldUnit (ι := I) hd (by rw [hz, map_zero])
  exact polyP_ne_zero hinj hc ((mul_eq_zero.mp h').resolve_left (pow_ne_zero _ hD))

theorem polyQ_degrees {D : Polynomial K} {N : I → Polynomial K} {m d' Hn : ℕ}
    (hdm : D.natDegree ≤ m) (hn : ∀ i, (N i).natDegree ≤ m) {jm : M → ℕ} {um : M → Multiset I}
    (hj : ∀ x, jm x ≤ Hn) (hu : ∀ x, Multiset.card (um x) ≤ d') (c : M → K) :
    Degrees (Hn + m * d') d' (polyQ D N d' jm um c) := by
  apply degreesSum
  intro x _
  have h1 := degreesMul (degreesMul (degreesMul (degreesConst (h := 0) (d := 0) (ι := I) (c x))
    (degreesPow (degreesZ (ι := I)) (jm x)))
    (degreesPow (degreesRaise (degreesInZ (ι := I) D) hdm (le_refl 0))
      (d' - Multiset.card (um x))))
    (degrees_txProd hdm hn (um x))
  have hm : m * (d' - Multiset.card (um x)) + m * Multiset.card (um x) = m * d' := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (hu x)]
  refine degreesRaise h1 ?_ ?_
  · have := hj x
    omega
  · have := hu x
    omega

/-- **The order bound from Theorem `fixedorder`.** For a tuple `g` with `TupleInput S g` and a
degree `d'`, there is `C` such that for all prefixes `τ = N/D` (`D(0) ≠ 0`, degrees `≤ m`), all
`Hn`, and all combinations `Φ = Σ_x c_x z^{j_x} ∏_{i∈u_x} (g_i − τ_i)` with distinct data
`(j_x, u_x)`, `j_x ≤ Hn`, `|u_x| ≤ d'` and `c ≠ 0`, some coefficient of `Φ` of index
`≤ C (Hn + m d' + 1)` is nonzero. `C` depends only on `S`, `g` and `d'`. -/
theorem order_of_data {S : Alphabet} (hs : PrimeSet S) {g : I → Series} [Fintype I]
    (hg : TupleInput S g) (d' : ℕ) :
    ∃ Cd : ℕ, ∀ (τ : I → Series) (D : Polynomial K) (N : I → Polynomial K) (m : ℕ),
      D.eval 0 ≠ 0 → D.natDegree ≤ m → (∀ i, (N i).natDegree ≤ m) →
      (∀ i, (D : Series) * τ i = (N i : Series)) →
      ∀ (Hn : ℕ) (M : Type) [Fintype M] (jm : M → ℕ) (um : M → Multiset I),
        Function.Injective (fun x => (jm x, um x)) → (∀ x, jm x ≤ Hn) →
        (∀ x, Multiset.card (um x) ≤ d') → ∀ c : M → K, c ≠ 0 →
        ∃ w ≤ Cd * (Hn + m * d' + 1), PowerSeries.coeff w
          (∑ x, c x • (PowerSeries.X ^ jm x * ((um x).map fun i => g i - τ i).prod)) ≠ 0 := by
  obtain ⟨Cd, hC⟩ := I4Contacto.fixedorder hs I g hg.1 hg.2 d'
  refine ⟨Cd, fun τ D N m hd0 hdm hn frac Hn M _ jm um hinj hj hu c hc => ?_⟩
  obtain ⟨n, hn', hcoef⟩ := hC (Hn + m * d') (polyQ D N d' jm um c)
    (polyQ_ne_zero N hd0 hinj hu hc) (polyQ_degrees hdm hn hj hu c)
  rw [clear_eval g τ frac jm um hu c, PowerSeries.coeff_mul] at hcoef
  obtain ⟨⟨b, w⟩, hmem, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoef
  have hle : b + w = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  exact ⟨w, by omega, right_ne_zero_of_mul ht⟩

end

end CandidateI.Thin.Comp
