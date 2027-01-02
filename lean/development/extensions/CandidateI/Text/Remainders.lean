import CandidateI.Opening.PascalPlaces
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Article I, Section 2, "Computing the rank"

"In each component take a common denominator `D`. Reduce the numerators modulo `D` by polynomial division with a fixed monomial order. A combination has zero remainder precisely when its fraction
is polynomial. Stacking the coefficient vectors of the remainders therefore gives an ordinary matrix over `K` whose rank is the desired class rank."

* `remainder`: the remainder of the division by `D ≠ 0` for a monomial order, as a `K`-linear map (`remainder_spec`, `remainder_unique`, `remainder_eq_zero_iff`).
* `zero_remainder_iff`: the third sentence.
* `rank_of_remainders`: the last one.
* `opening_remainders`: the remainders `1, X, 1 - X` of the opening example.

No external input is used.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial
open I4Base.Operators (symbolClass polynomialRows mem_polynomialRows)
open scoped Classical MonomialOrder

namespace CandidateI.Text.Remainders
noncomputable section

section Division
variable {σ : Type} (m : MonomialOrder σ) {D : MvPolynomial σ K}

/-- No monomial of `r` is divisible by the leading monomial of `D`. -/
def Reduced (D r : MvPolynomial σ K) : Prop := ∀ c ∈ r.support, ¬ m.degree D ≤ c

theorem exists_remainder (hD : D ≠ 0) (P : MvPolynomial σ K) : ∃ r, Reduced m D r ∧ D ∣ P - r := by
  obtain ⟨g, r, e, -, red⟩ := m.div_single (b := D) (isUnit_iff_ne_zero.mpr (m.leadingCoeff_ne_zero_iff.mpr hD)) P
  exact ⟨r, red, g, by rw [e, add_sub_cancel_right, mul_comm]⟩

/-- A reduced polynomial that is a multiple of `D` is zero. -/
theorem eq_zero_of_dvd (hD : D ≠ 0) {r : MvPolynomial σ K} (red : Reduced m D r) (dvd : D ∣ r) : r = 0 := by
  by_contra ne
  obtain ⟨g, rfl⟩ := dvd
  have g0 : g ≠ 0 := right_ne_zero_of_mul ne
  refine red _ (m.degree_mem_support ne) ?_
  rw [m.degree_mul hD g0]
  exact self_le_add_right _ _

theorem reduced_combination {r r' : MvPolynomial σ K} (h : Reduced m D r) (h' : Reduced m D r') (c : K) : Reduced m D (r - c • r') := by
  intro x hx
  rcases Finset.mem_union.mp (MvPolynomial.support_sub σ r (c • r') hx) with hx | hx
  · exact h x hx
  · exact h' x (MvPolynomial.support_smul hx)

theorem remainder_eq (hD : D ≠ 0) {P r r' : MvPolynomial σ K} (h : Reduced m D r) (hr : D ∣ P - r) (h' : Reduced m D r') (hr' : D ∣ P - r') : r = r' := by
  have z := eq_zero_of_dvd m hD (r := r - (1 : K) • r') (reduced_combination m h h' 1) (by
    rw [one_smul]
    have e := dvd_sub hr' hr
    rwa [sub_sub_sub_cancel_left] at e)
  rwa [one_smul, sub_eq_zero] at z

/-- The remainder of the division by `D ≠ 0` with respect to the monomial order `m`. It is linear over `K`. -/
def remainder (hD : D ≠ 0) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K where
  toFun P := (exists_remainder m hD P).choose
  map_add' P Q := by
    obtain ⟨h1, d1⟩ := (exists_remainder m hD P).choose_spec
    obtain ⟨h2, d2⟩ := (exists_remainder m hD Q).choose_spec
    obtain ⟨h3, d3⟩ := (exists_remainder m hD (P + Q)).choose_spec
    refine remainder_eq m hD h3 d3 ?_ ?_
    · have h := reduced_combination m h1 h2 (-1)
      rwa [neg_one_smul, sub_neg_eq_add] at h
    · rw [add_sub_add_comm]
      exact dvd_add d1 d2
  map_smul' c P := by
    obtain ⟨h1, d1⟩ := (exists_remainder m hD P).choose_spec
    obtain ⟨h3, d3⟩ := (exists_remainder m hD (c • P)).choose_spec
    refine remainder_eq m hD h3 d3 (fun x hx => h1 x (MvPolynomial.support_smul hx)) ?_
    rw [RingHom.id_apply, ← smul_sub, MvPolynomial.smul_eq_C_mul]
    exact d1.mul_left _

/-- No monomial of the remainder is divisible by the leading monomial of `D`, and the difference is a multiple of `D`. -/
theorem remainder_spec (hD : D ≠ 0) (P : MvPolynomial σ K) : Reduced m D (remainder m hD P) ∧ D ∣ P - remainder m hD P :=
  (exists_remainder m hD P).choose_spec

/-- These two properties determine the remainder. -/
theorem remainder_unique (hD : D ≠ 0) {P r : MvPolynomial σ K} (red : Reduced m D r) (dvd : D ∣ P - r) : remainder m hD P = r :=
  remainder_eq m hD (remainder_spec m hD P).1 (remainder_spec m hD P).2 red dvd

theorem remainder_eq_zero_iff (hD : D ≠ 0) (P : MvPolynomial σ K) : remainder m hD P = 0 ↔ D ∣ P := by
  obtain ⟨red, dvd⟩ := remainder_spec m hD P
  constructor
  · intro h
    rwa [h, sub_zero] at dvd
  · intro h
    exact eq_zero_of_dvd m hD red ((dvd_sub_right h).mp dvd)

end Division

/-! ### The class rank -/

variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Section 2, "Computing the rank"**: "A combination has zero remainder precisely when its fraction is polynomial." Here `B_i = N_i/D`. Uses: none. -/
theorem zero_remainder_iff (m : MonomialOrder S) {D : MvPolynomial S K} (hD : D ≠ 0) {B : I → RowRing S} {N : I → MvPolynomial S K}
    (eq : ∀ i, (D : RowRing S) * B i = N i) (c : I → K) :
    ∑ i, c i • remainder m hD (N i) = 0 ↔ (∑ i, c i • B i) ∈ polynomialRows S := by
  have sum : (D : RowRing S) * ∑ i, c i • B i = ((∑ i, c i • N i : MvPolynomial S K) : RowRing S) := by
    change _ = I4Base.Operators.rowInclusion S (∑ i, c i • N i)
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).trans ((congrArg (c i • ·) (eq i)).trans (map_smul (I4Base.Operators.rowInclusion S) (c i) (N i)).symm)
  have pull : ∑ i, c i • remainder m hD (N i) = remainder m hD (∑ i, c i • N i) := by simp only [map_sum, map_smul]
  rw [pull, remainder_eq_zero_iff, mem_polynomialRows]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have D0 : (D : RowRing S) ≠ 0 := fun h => hD (MvPolynomial.coe_eq_zero_iff.mp h)
    exact mul_left_cancel₀ D0 (by rw [sum, hQ, MvPolynomial.coe_mul])
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, MvPolynomial.coe_injective S K (by rw [← sum, ← hQ, MvPolynomial.coe_mul])⟩

/-- Two finite lists with the same linear relations span spaces of the same dimension. -/
theorem finrank_eq_of_relations {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {v : I → V} {w : I → W}
    (h : ∀ c : I → K, Fintype.linearCombination K v c = 0 ↔ Fintype.linearCombination K w c = 0) :
    Module.finrank K (Submodule.span K (Set.range v)) = Module.finrank K (Submodule.span K (Set.range w)) := by
  have ker : (Fintype.linearCombination K v).ker = (Fintype.linearCombination K w).ker := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact h c
  have a := (Fintype.linearCombination K v).finrank_range_add_finrank_ker
  have b := (Fintype.linearCombination K w).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination] at a b
  rw [ker] at a
  omega

/-- **Section 2, "Computing the rank"**: "Stacking the coefficient vectors of the remainders therefore gives an ordinary matrix over `K` whose rank is the desired class rank." In the component `Θ` the
denominator is `D_Θ` and `B_{iΘ} = N_{iΘ}/D_Θ`. The row `i` of the matrix consists of the coefficients of the remainders of `N_{iΘ}` modulo `D_Θ`, for all `Θ` and all monomials of a finite set `T` that contains
the monomials of all these remainders. Uses: none. -/
theorem rank_of_remainders (m : MonomialOrder S) {D : L → MvPolynomial S K} (hD : ∀ Θ, D Θ ≠ 0) {B : I → L → RowRing S} {N : I → L → MvPolynomial S K}
    (eq : ∀ i Θ, (D Θ : RowRing S) * B i Θ = N i Θ) {T : Finset (S →₀ ℕ)} (hT : ∀ i Θ, (remainder m (hD Θ) (N i Θ)).support ⊆ T) :
    (Matrix.of fun (i : I) (x : L × T) => (remainder m (hD x.1) (N i x.1)).coeff x.2.val).rank = I4Base.Operators.classRank B := by
  rw [Matrix.rank_eq_finrank_span_row, I4Base.Operators.classRank]
  refine finrank_eq_of_relations fun c => ?_
  have left : (∑ i, c i • (Matrix.of fun (i : I) (x : L × T) => (remainder m (hD x.1) (N i x.1)).coeff x.2.val).row i = 0) ↔
      ∀ Θ, ∑ i, c i • remainder m (hD Θ) (N i Θ) = 0 := by
    have value (Θ : L) (a : S →₀ ℕ) : (∑ i, c i • remainder m (hD Θ) (N i Θ)).coeff a = ∑ i, c i * (remainder m (hD Θ) (N i Θ)).coeff a := by
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun i _ => MvPolynomial.coeff_smul _ _ _
    constructor
    · intro h Θ
      refine MvPolynomial.ext _ _ fun a => ?_
      rw [value]
      change _ = (0 : K)
      by_cases ha : a ∈ T
      · have e := congrFun h (Θ, ⟨a, ha⟩)
        rw [Finset.sum_apply] at e
        exact e
      · exact Finset.sum_eq_zero fun i _ => by rw [MvPolynomial.notMem_support_iff.mp fun u => ha (hT i Θ u), mul_zero]
    · intro h
      funext ⟨Θ, a⟩
      rw [Finset.sum_apply]
      exact (value Θ a).symm.trans (congrArg (fun P : MvPolynomial S K => P.coeff a.val) (h Θ))
  have right : Fintype.linearCombination K (symbolClass ∘ B) c = 0 ↔ ∀ Θ, (∑ i, c i • B i Θ) ∈ polynomialRows S := by
    have value (Θ : L) : Fintype.linearCombination K (symbolClass ∘ B) c Θ = (polynomialRows S).mkQ (∑ i, c i • B i Θ) := by
      simp [Fintype.linearCombination_apply, symbolClass, Finset.sum_apply]
    constructor
    · intro h Θ
      refine (Submodule.Quotient.mk_eq_zero _).mp ?_
      exact (value Θ).symm.trans (congrFun h Θ)
    · intro h
      funext Θ
      exact (value Θ).trans ((Submodule.Quotient.mk_eq_zero _).mpr (h Θ))
  exact left.trans ((forall_congr' fun Θ => zero_remainder_iff m (hD Θ) (fun i => eq i Θ) c).trans right.symm)

/-! ### The opening example -/

theorem denominator_ne_zero {σ : Type} (x y : σ) : (1 - X x - X y : MvPolynomial σ K) ≠ 0 := fun h => by
  have e := congrArg constantCoeff h
  simp at e

/-- **Section 2, "Computing the rank"**: "For the opening example, the coefficient vectors of the remainders `1, X, 1 - X` in the basis `1, X` are precisely the rows of the displayed matrix. The discarded
multiple of `1 - X - Y` accounts for the translation by `-α`." The symbols of `G(z), G(z²), G(z³)` are `1/D`, `X/D`, `Y/D` with `D = 1 - X - Y`. For a monomial order with `X < Y`:
(1) the remainders of `1, X, Y` modulo `D` are `1, X, 1 - X`;
(2) their coefficients at the monomials `1, X` are the rows `(1, 0)`, `(0, 1)`, `(1, -1)` of the displayed matrix (`openingMatrix`);
(3) `Y = -D + (1 - X)`; the discarded multiple `-D` contributes the polynomial `-1 = -D/D`, which on the seed `z` is the function `-z`.
Uses: none. -/
theorem opening_remainders {σ : Type} {x y : σ} (ne : x ≠ y) (m : MonomialOrder σ) (lt : Finsupp.single x 1 ≺[m] Finsupp.single y 1) :
    let hD := denominator_ne_zero x y
    (remainder m hD 1 = 1 ∧ remainder m hD (X x) = X x ∧ remainder m hD (X y) = 1 - X x) ∧
    (∀ (i : Fin 3) (j : Fin 2), (remainder m hD (![1, X x, X y] i)).coeff (![0, Finsupp.single x 1] j) = CandidateI.Opening.openingMatrix i j) ∧
    (X y : MvPolynomial σ K) = -(1 - X x - X y) + (1 - X x) := by
  intro hD
  have y0 : Finsupp.single y 1 ≠ (0 : σ →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  have x0 : Finsupp.single x 1 ≠ (0 : σ →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  have lead : m.degree (1 - X x - X y : MvPolynomial σ K) = Finsupp.single y 1 := by
    have l1 : m.toSyn (m.degree (1 : MvPolynomial σ K)) < m.toSyn (Finsupp.single y 1) := by
      rw [← C_1, m.degree_C, map_zero]
      exact m.toSyn_lt_iff_ne_zero.mpr fun h => y0 (m.toSyn.injective (h.trans (map_zero _).symm))
    have l2 : m.toSyn (m.degree (1 - X x : MvPolynomial σ K)) < m.toSyn (m.degree (X y : MvPolynomial σ K)) := by
      rw [m.degree_X]
      refine lt_of_le_of_lt m.degree_sub_le (max_lt l1 ?_)
      rw [m.degree_X]
      exact lt
    rw [← neg_sub, m.degree_neg, m.degree_sub_of_lt l2, m.degree_X]
  have small {r : MvPolynomial σ K} (h : ∀ c ∈ r.support, c = 0 ∨ c = Finsupp.single x 1) : Reduced m (1 - X x - X y : MvPolynomial σ K) r := by
    intro c hc le
    rw [lead] at le
    have e := le y
    rw [Finsupp.single_eq_same] at e
    rcases h c hc with rfl | rfl
    · exact absurd e (by simp)
    · rw [Finsupp.single_eq_of_ne ne.symm] at e
      exact absurd e (by simp)
  have one : ∀ c ∈ (1 : MvPolynomial σ K).support, c = 0 ∨ c = Finsupp.single x 1 := fun c hc => by
    rw [MvPolynomial.support_one] at hc
    exact Or.inl (Finset.mem_singleton.mp hc)
  have var : ∀ c ∈ (X x : MvPolynomial σ K).support, c = 0 ∨ c = Finsupp.single x 1 := fun c hc => by
    rw [MvPolynomial.support_X] at hc
    exact Or.inr (Finset.mem_singleton.mp hc)
  have r1 : remainder m hD 1 = 1 := remainder_unique m hD (small one) (by rw [sub_self]; exact dvd_zero _)
  have r2 : remainder m hD (X x) = X x := remainder_unique m hD (small var) (by rw [sub_self]; exact dvd_zero _)
  have r3 : remainder m hD (X y) = 1 - X x := by
    refine remainder_unique m hD (small fun c hc => ?_) ⟨-1, by ring⟩
    exact (Finset.mem_union.mp (MvPolynomial.support_sub σ _ _ hc)).elim (one c) (var c)
  refine ⟨⟨r1, r2, r3⟩, fun i j => ?_, by ring⟩
  fin_cases i
  · change (remainder m hD 1).coeff _ = _
    rw [r1]
    fin_cases j <;> simp [CandidateI.Opening.openingMatrix, MvPolynomial.coeff_one, x0.symm]
  · change (remainder m hD (X x)).coeff _ = _
    rw [r2]
    fin_cases j <;> simp [CandidateI.Opening.openingMatrix, MvPolynomial.coeff_X, x0]
  · change (remainder m hD (X y)).coeff _ = _
    rw [r3]
    fin_cases j <;> simp [CandidateI.Opening.openingMatrix, MvPolynomial.coeff_one, MvPolynomial.coeff_X, x0, x0.symm]

/-- There are monomial orders with `X < Y`, for instance a lexicographic one. -/
theorem exists_order {σ : Type} [Fintype σ] {x y : σ} (ne : x ≠ y) : ∃ m : MonomialOrder.{0, 0} σ, Finsupp.single x 1 ≺[m] Finsupp.single y 1 := by
  let e := Fintype.equivFin σ
  rcases lt_or_gt_of_ne (e.injective.ne ne) with h | h
  · let _ : LinearOrder σ := LinearOrder.lift' (fun s => OrderDual.toDual (e s)) (OrderDual.toDual.injective.comp e.injective)
    have h' : y < x := h
    exact ⟨MonomialOrder.lex, MonomialOrder.lex_lt_iff.mpr (Finsupp.Lex.single_lt_iff.mpr h')⟩
  · let _ : LinearOrder σ := LinearOrder.lift' e e.injective
    have h' : y < x := h
    exact ⟨MonomialOrder.lex, MonomialOrder.lex_lt_iff.mpr (Finsupp.Lex.single_lt_iff.mpr h')⟩

end
end CandidateI.Text.Remainders
