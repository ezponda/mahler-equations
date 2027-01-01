import CandidateI.Printed.TwoOperator

/-!
# Remark 8.8 (`twobases`), last sentence: the twist product for `1 - V₂₀ - V₃₀ - V₄₅`

Article I, Section 8 (`local.tex`, lines 401 to 402): "For `P` above, `a₁ = (2,0,1)`, `a₂ = (0,2,1)`,
`m = 2`, and `N` is the product just computed", that is `(1 - V₂₀ - V₄₅)² - V₂₀ V₄₅`.

`p, q, r` are three distinct variables, `2, 3, 5` in the paper: `ray p r = (2,0,1)`, `ray q r = (0,2,1)`,
`middle p q r = (1,1,1)`. The characters, the twists and the index `m` are those of
`CandidateI.Printed.Twists`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Twists

section Example
variable {σ : Type} {F : Type} [Field F]

/-- The exponent `(2,0,1)` for `ray p r`, and `(0,2,1)` for `ray q r`. -/
def ray (p r : σ) : σ →₀ ℕ := Finsupp.single p 2 + Finsupp.single r 1

/-- The exponent `(1,1,1)`. -/
def middle (p q r : σ) : σ →₀ ℕ := Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1

theorem ray_add (p q r : σ) : ray p r + ray q r = middle p q r + middle p q r := by
  have e (x : σ) : (Finsupp.single x 2 : σ →₀ ℕ) = Finsupp.single x 1 + Finsupp.single x 1 :=
    Finsupp.single_add x 1 1
  rw [ray, ray, middle, e p, e q]
  abel

theorem ray_middle (p q r i : σ) : (ray p r i : ℚ) + ray q r i = 2 * middle p q r i := by
  have h := DFunLike.congr_fun (ray_add p q r) i
  rw [Finsupp.add_apply, Finsupp.add_apply] at h
  have h' : ((ray p r i + ray q r i : ℕ) : ℚ) = ((middle p q r i + middle p q r i : ℕ) : ℚ) := by rw [h]
  push_cast at h'
  linarith

section Values
variable {p q r : σ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
include hpq hpr hqr

theorem ray_values : ray p r p = 2 ∧ ray p r q = 0 ∧ ray p r r = 1 ∧ ray q r p = 0 ∧ ray q r q = 2 ∧
    ray q r r = 1 ∧ middle p q r p = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ray, middle, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]

theorem ray_independent (x y : ℚ) (h : ∀ i, x * ray p r i + y * ray q r i = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨a, b, -, c, d, -, -⟩ := ray_values hpq hpr hqr
  have hp := h p
  have hq := h q
  rw [a, c] at hp
  rw [b, d] at hq
  push_cast at hp hq
  constructor <;> linarith

omit hpq hpr hqr in
theorem middle_plane (p q r : σ) : toInt (middle p q r) ∈ planeLattice (ray p r) (ray q r) := by
  refine ⟨1 / 2, 1 / 2, fun i => ?_⟩
  have h := ray_middle p q r i
  change ((middle p q r i : ℤ) : ℚ) = _
  rw [Int.cast_natCast]
  linarith

omit hpq hpr hqr in
theorem edge_mem (p q r : σ) (m n : ℤ) (v : planeLattice (ray p r) (ray q r))
    (h : ∀ i, (v.val i : ℚ) = m * ray p r i + n * ray q r i) :
    (edgeLattice (ray p r) (ray q r)).mkQ v = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_span_pair.mpr ⟨m, n, funext fun i => ?_⟩
  have e : ((m * ray p r i + n * ray q r i : ℤ) : ℚ) = (v.val i : ℚ) := by
    rw [h i]
    push_cast
    rfl
  exact_mod_cast e

/-- The class of `(1,1,1)`. -/
abbrev middleClass (p q r : σ) : Classes (ray p r) (ray q r) :=
  (edgeLattice (ray p r) (ray q r)).mkQ ⟨_, middle_plane p q r⟩

/-- `Λ_W / Λ'` consists of the classes of `0` and of `(1,1,1)`. -/
theorem class_cases (c : Classes (ray p r) (ray q r)) : c = 0 ∨ c = middleClass p q r := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨x, y, h⟩ := v.property
  obtain ⟨a, b, c, d, e, f, -⟩ := ray_values hpq hpr hqr
  have hp := h p
  have hq := h q
  have hr := h r
  rw [a, d] at hp
  rw [b, e] at hq
  rw [c, f] at hr
  push_cast at hp hq hr
  have total : v.val p + v.val q = 2 * v.val r := by
    have : (v.val p : ℚ) + v.val q = 2 * v.val r := by linarith
    exact_mod_cast this
  rcases Int.even_or_odd' (v.val p) with ⟨m, hm | hm⟩
  · left
    have hx : x = m := by
      rw [hm] at hp
      push_cast at hp
      linarith
    have hy : y = ((v.val r - m : ℤ) : ℚ) := by
      push_cast
      linarith
    exact edge_mem p q r m (v.val r - m) v fun i => by rw [h i, hx, hy]
  · right
    have hx : x = m + 1 / 2 := by
      rw [hm] at hp
      push_cast at hp
      linarith
    have hy : y = ((v.val r - m - 1 : ℤ) : ℚ) + 1 / 2 := by
      push_cast
      linarith
    rw [← sub_eq_zero, ← map_sub]
    refine edge_mem p q r m (v.val r - m - 1) _ fun i => ?_
    have s := ray_middle p q r i
    change ((v.val i - (middle p q r i : ℤ) : ℤ) : ℚ) = _
    rw [Int.cast_sub, h i, hx, hy, Int.cast_natCast]
    linear_combination (1 / 2 : ℚ) * s

theorem middle_ne : middleClass p q r ≠ 0 := by
  intro h
  rw [middleClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨m, n, e⟩ := Submodule.mem_span_pair.mp h
  obtain ⟨a, -, -, d, -, -, g⟩ := ray_values hpq hpr hqr
  have := congrFun e p
  change m * (ray p r p : ℤ) + n * (ray q r p : ℤ) = (middle p q r p : ℤ) at this
  rw [a, d, g] at this
  push_cast at this
  omega

/-- The index `m` of `Λ'` in `Λ_W` is `2`. -/
theorem index_two : Nat.card (Classes (ray p r) (ray q r)) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨0, middleClass p q r, (middle_ne hpq hpr hqr).symm, ?_⟩
  refine Set.eq_univ_of_forall fun c => ?_
  rcases class_cases hpq hpr hqr c with h | h
  · exact Or.inl h
  · exact Or.inr h

end Values

variable (p q r : σ)

theorem weight_of_class {a₁ a₂ : σ →₀ ℕ} (χ : Characters F a₁ a₂) {e : σ →₀ ℕ}
    (he : toInt e ∈ planeLattice a₁ a₂) (zero : (edgeLattice a₁ a₂).mkQ ⟨_, he⟩ = 0) :
    weight χ e = 1 := by
  rw [weight, dite_eq_left he, zero, ofAdd_zero, map_one, Units.val_one]

theorem weight_left (χ : Characters F (ray p r) (ray q r)) : weight χ (ray p r) = 1 := by
  have h : toInt (ray p r) ∈ planeLattice (ray p r) (ray q r) :=
    ⟨1, 0, fun i => by change ((ray p r i : ℤ) : ℚ) = _; push_cast; ring⟩
  refine weight_of_class χ h (edge_mem p q r 1 0 _ fun i => ?_)
  change ((ray p r i : ℤ) : ℚ) = _
  push_cast
  ring

theorem weight_right (χ : Characters F (ray p r) (ray q r)) : weight χ (ray q r) = 1 := by
  have h : toInt (ray q r) ∈ planeLattice (ray p r) (ray q r) :=
    ⟨0, 1, fun i => by change ((ray q r i : ℤ) : ℚ) = _; push_cast; ring⟩
  refine weight_of_class χ h (edge_mem p q r 0 1 _ fun i => ?_)
  change ((ray q r i : ℤ) : ℚ) = _
  push_cast
  ring

theorem weight_middle (χ : Characters F (ray p r) (ray q r)) :
    weight χ (middle p q r) = 1 ∨ weight χ (middle p q r) = -1 := by
  refine mul_self_eq_one_iff.mp ?_
  rw [← weight_add χ (middle_plane p q r) (middle_plane p q r), ← ray_add p q r]
  have hl : toInt (ray p r) ∈ planeLattice (ray p r) (ray q r) :=
    ⟨1, 0, fun i => by change ((ray p r i : ℤ) : ℚ) = _; push_cast; ring⟩
  have hr : toInt (ray q r) ∈ planeLattice (ray p r) (ray q r) :=
    ⟨0, 1, fun i => by change ((ray q r i : ℤ) : ℚ) = _; push_cast; ring⟩
  rw [weight_add χ hl hr, weight_left, weight_right, one_mul]

/-- The polynomial `P = 1 - X^(2,0,1) - X^(1,1,1) - X^(0,2,1)`. -/
def exampleP (F : Type) [Field F] (p q r : σ) : MvPolynomial σ F :=
  1 - monomial (ray p r) 1 - monomial (middle p q r) 1 - monomial (ray q r) 1

/-- The twists of `P`. -/
theorem twist_example (χ : Characters F (ray p r) (ray q r)) :
    twist χ (exampleP F p q r) = 1 - monomial (ray p r) 1 -
      monomial (middle p q r) (weight χ (middle p q r)) - monomial (ray q r) 1 := by
  ext e
  rw [coeff_twist, exampleP]
  simp only [coeff_sub, coeff_one, coeff_monomial]
  have k (a : σ →₀ ℕ) (c : F) (h : weight χ a = c) :
      weight χ e * (if a = e then 1 else 0) = if a = e then c else 0 := by
    split_ifs with t
    · rw [← t, h, mul_one]
    · rw [mul_zero]
  rw [mul_sub, mul_sub, mul_sub, k 0 1 (weight_zero χ), k _ 1 (weight_left p q r χ), k _ _ rfl,
    k _ 1 (weight_right p q r χ)]

/-- **Remark 8.8 (`twobases`), last sentence.** Let `p, q, r` be distinct variables (`2, 3, 5` in the
paper), `a₁ = (2,0,1)`, `a₂ = (0,2,1)`. They are linearly independent, the support of
`P = 1 - X^{a₁} - X^{(1,1,1)} - X^{a₂}` lies in the cone that they generate, so that `two_dilations` and
`operator_of_rays` apply; the index `m` of `Λ'` in `Λ_W` is `2`; and the product `N` of the `2` twists of
`P` is `(1 - X^{a₁} - X^{a₂})² - X^{a₁} X^{a₂}`, which is also
`P (1 - X^{a₁} - X^{a₂} + X^{(1,1,1)})`, the product displayed in the remark. Uses: none. -/
theorem twist_product_example [IsAlgClosed F] [CharZero F] [Finite σ] {p q r : σ} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    (∀ x y : ℚ, (∀ i, x * ray p r i + y * ray q r i = 0) → x = 0 ∧ y = 0) ∧
    (∀ e ∈ (exampleP F p q r).support, InCone (ray p r) (ray q r) e) ∧
    Nat.card (Classes (ray p r) (ray q r)) = 2 ∧
    ∀ [Fintype (Characters F (ray p r) (ray q r))],
      ∏ χ : Characters F (ray p r) (ray q r), twist χ (exampleP F p q r) =
          (1 - monomial (ray p r) 1 - monomial (ray q r) 1) ^ 2 -
            monomial (ray p r) 1 * monomial (ray q r) 1 ∧
        ∏ χ : Characters F (ray p r) (ray q r), twist χ (exampleP F p q r) =
          exampleP F p q r * (1 - monomial (ray p r) 1 - monomial (ray q r) 1 +
            monomial (middle p q r) 1) := by
  refine ⟨ray_independent hpq hpr hqr, fun e he => ?_, index_two hpq hpr hqr, ?_⟩
  · rw [mem_support_iff, exampleP] at he
    simp only [coeff_sub, coeff_one, coeff_monomial] at he
    by_cases h0 : 0 = e
    · exact ⟨0, 0, le_rfl, le_rfl, fun i => by rw [← h0]; simp⟩
    by_cases h1 : ray p r = e
    · exact ⟨1, 0, zero_le_one, le_rfl, fun i => by rw [← h1]; ring⟩
    by_cases h2 : middle p q r = e
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun i => ?_⟩
      have h := ray_middle p q r i
      rw [← h2]
      linarith
    by_cases h3 : ray q r = e
    · exact ⟨0, 1, le_rfl, zero_le_one, fun i => by rw [← h3]; ring⟩
    refine absurd ?_ he
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    ring
  intro fin
  let A := Multiplicative (Classes (ray p r) (ray q r))
  have expo : NeZero ((Monoid.exponent A : ℕ) : F) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have roots : HasEnoughRootsOfUnity F (Monoid.exponent A) := inferInstance
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A F
    (a := Multiplicative.ofAdd (middleClass p q r))
    (fun h => middle_ne hpq hpr hqr (Multiplicative.ofAdd.injective h))
  have value (χ : Characters F (ray p r) (ray q r)) :
      weight χ (middle p q r) = ((χ (Multiplicative.ofAdd (middleClass p q r)) : Fˣ) : F) := by
    rw [weight, dite_eq_left (middle_plane p q r)]
  have minus : weight ψ (middle p q r) = -1 := by
    refine (weight_middle p q r ψ).resolve_left fun h => hψ (Units.ext ?_)
    rw [← value, h, Units.val_one]
  have plus : weight (1 : Characters F (ray p r) (ray q r)) (middle p q r) = 1 := by
    rw [value, MonoidHom.one_apply, Units.val_one]
  have determined (χ χ' : Characters F (ray p r) (ray q r))
      (h : weight χ (middle p q r) = weight χ' (middle p q r)) : χ = χ' := by
    refine MonoidHom.ext fun c => ?_
    rcases class_cases hpq hpr hqr (Multiplicative.toAdd c) with z | z
    · have e : c = 1 := Multiplicative.toAdd.injective z
      rw [e, map_one, map_one]
    · have e : c = Multiplicative.ofAdd (middleClass p q r) := Multiplicative.toAdd.injective z
      rw [e]
      exact Units.ext (by rw [← value, ← value, h])
  have ne : (1 : Characters F (ray p r) (ray q r)) ≠ ψ := by
    intro h
    rw [← h, plus] at minus
    norm_num at minus
  have all : (Finset.univ : Finset (Characters F (ray p r) (ray q r))) = {1, ψ} := by
    ext χ
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    rcases weight_middle p q r χ with h | h
    · exact Or.inl (determined _ _ (h.trans plus.symm))
    · exact Or.inr (determined _ _ (h.trans minus.symm))
  have square : (monomial (middle p q r) (1 : F)) * monomial (middle p q r) 1 =
      monomial (ray p r) 1 * monomial (ray q r) 1 := by
    rw [monomial_mul_monomial, monomial_mul_monomial, ray_add]
  have second : ∏ χ : Characters F (ray p r) (ray q r), twist χ (exampleP F p q r) =
      exampleP F p q r * (1 - monomial (ray p r) 1 - monomial (ray q r) 1 +
        monomial (middle p q r) 1) := by
    rw [all, Finset.prod_pair ne, twist_example, twist_example, plus, minus, map_neg, exampleP]
    ring
  refine ⟨?_, second⟩
  rw [second, exampleP]
  linear_combination -square

/-- For primes `2, 3, 5` of an alphabet, `s(2,0,1) = 20`, `s(0,2,1) = 45`, `s(1,1,1) = 30`. -/
theorem example_index {S : Alphabet} {p q r : S} (hp : p.val = 2) (hq : q.val = 3) (hr : r.val = 5) :
    index S (ray p r) = 20 ∧ index S (ray q r) = 45 ∧ index S (middle p q r) = 30 := by
  have one (x : S) (n : ℕ) : index S (Finsupp.single x n) = x.val ^ n := by
    rw [index, Finset.prod_eq_single x]
    · rw [Finsupp.single_eq_same]
    · intro y _ h
      rw [Finsupp.single_apply, ite_eq_right h.symm, pow_zero]
    · exact fun h => absurd (Finset.mem_univ x) h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ray, middle, indexAdd, one, hp, hq, hr] <;> norm_num

end Example

end CandidateI.Printed.Twists
