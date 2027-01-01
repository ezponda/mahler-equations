import CandidateI.Width

/-!
# Remark `fourconditions` of Article I-R9: (a) ⇒ (b) and the three strictness examples

The conditions of the remark, for operators `P_i ∈ K[X_σ]`:
(a) the `P_i` together involve at most two variables (primes);
(b) `dim_ℚ span_ℚ ⋃_i supp P_i ≤ 2`;
(c) condition (1) of Theorem A, `dim_ℚ Σ_i L(P_i) ≤ 2`;
(d) the hypothesis of Corollary `twodirections` (`dim span supp Δ ≤ 2`).

This file proves (a) ⇒ (b) (`b_of_a`) and the operator-level content of the three
examples, for any alphabet and any distinct variables `p, q, r, t` (printed: the primes
`2, 3, 5, 7`):
* `1 - X_p - X_q X_r` satisfies (b) but not (a) (`ex1_b`, `ex1_not_a`);
* `X_t (1 - X_p - X_q)` satisfies (c) but not (b) (`ex2_c`, `ex2_not_b`);
* `(1 - X_p - X_q)(1 - X_r - X_t)` does not satisfy (c), its exponent differences span four
  dimensions (`ex3_not_c`), while `Δ = 1 - X_p - X_q` divides it, has `Δ(0) ≠ 0` and
  `dim span supp Δ ≤ 2` (`ex3_delta`).
Not formalized here: the right-hand sides of the examples and the identification of `Δ`
with the normalized least common multiple of the reduced denominators of the solution.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MvPolynomial Finsupp

namespace CandidateI.FourExamples
noncomputable section

variable {σ K : Type*} [Field K] [DecidableEq σ]

/-- Condition (a) for a list: all monomials involve only the variables `u, v`. -/
def AtMostTwo {I : Type*} (P : I → MvPolynomial σ K) : Prop :=
  ∃ u v : σ, ∀ i, ∀ a ∈ (P i).support, ∀ j, a j ≠ 0 → j = u ∨ j = v

/-- The space of condition (b): `span_ℚ ⋃_i supp P_i` (exponent vectors in `ℚ^σ`). -/
def spanSupp {I : Type*} (P : I → MvPolynomial σ K) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ (⋃ i, Width.vec '' ((P i).support : Set (σ →₀ ℕ)))

theorem vec_single (p : σ) : Width.vec (Finsupp.single p 1) = Pi.single p (1 : ℚ) := by
  funext j
  by_cases h : j = p
  · subst h
    simp [Width.vec]
  · simp [Width.vec, Finsupp.single_apply, Pi.single_apply, h, Ne.symm h]

theorem vec_add (a b : σ →₀ ℕ) : Width.vec (a + b) = Width.vec a + Width.vec b := by
  funext j
  simp [Width.vec]

theorem vec_zero : Width.vec (0 : σ →₀ ℕ) = 0 := by
  funext j
  simp [Width.vec]

theorem X_eq (n : σ) : (X n : MvPolynomial σ K) = monomial (Finsupp.single n 1) 1 := rfl

theorem XX (q r : σ) :
    (X q * X r : MvPolynomial σ K) = monomial (Finsupp.single q 1 + Finsupp.single r 1) 1 := by
  rw [X_eq, X_eq, monomial_mul_monomial, one_mul]

theorem ne_at {a b : σ →₀ ℕ} (j : σ) (h : a j ≠ b j) : a ≠ b := fun e => h (by rw [e])

/-- Two-dimensional bound from a span of two vectors. -/
theorem finrank_le_two [Fintype σ] {W : Submodule ℚ (σ → ℚ)} (x y : σ → ℚ)
    (h : W ≤ Submodule.span ℚ (Set.range ![x, y])) : Module.finrank ℚ W ≤ 2 :=
  calc Module.finrank ℚ W ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range ![x, y])) :=
        Submodule.finrank_mono h
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card (R := ℚ) _
    _ = 2 := Fintype.card_fin 2

/-- Lower bound from `n` distinct coordinate vectors in a subspace. -/
theorem le_finrank [Fintype σ] {W : Submodule ℚ (σ → ℚ)} {n : ℕ} (s : Fin n → σ)
    (hs : Function.Injective s) (h : ∀ i, Pi.single (s i) (1 : ℚ) ∈ W) :
    n ≤ Module.finrank ℚ W := by
  have li : LinearIndependent ℚ fun i => (Pi.single (s i) (1 : ℚ) : σ → ℚ) := by
    rw [linearIndependent_iff']
    intro t g hg j hj
    have hj' := congrFun hg (s j)
    simpa [Finset.sum_apply, Pi.single_apply, hs.eq_iff, hj] using hj'
  have sub : Submodule.span ℚ (Set.range fun i => (Pi.single (s i) (1 : ℚ) : σ → ℚ)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range fun i => (Pi.single (s i) (1 : ℚ) : σ → ℚ))) :=
        (finrank_span_eq_card li).symm
    _ ≤ Module.finrank ℚ W := Submodule.finrank_mono sub

/-! ### (a) ⇒ (b) -/

/-- **(a) ⇒ (b)**: if all monomials of the `P_i` involve only two variables, then
`dim span ⋃ supp P_i ≤ 2`. -/
theorem b_of_a [Fintype σ] {I : Type*} (P : I → MvPolynomial σ K) (h : AtMostTwo P) :
    Module.finrank ℚ (spanSupp P) ≤ 2 := by
  obtain ⟨u, v, h⟩ := h
  apply finrank_le_two (Pi.single u (1 : ℚ)) (Pi.single v (1 : ℚ))
  rw [spanSupp, Submodule.span_le]
  intro w hw
  obtain ⟨i, a, ha, rfl⟩ := Set.mem_iUnion.mp hw
  rw [Width.vec_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : a j = 0
  · simp [hj]
  · rcases h i a (Finset.mem_coe.mp ha) j hj with rfl | rfl
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)

/-! ### Example 1: `1 - X_p - X_q X_r` satisfies (b) but not (a) -/

section Ex1

variable (p q r : σ)

theorem coeff_ex1 (a : σ →₀ ℕ) :
    (1 - X p - X q * X r : MvPolynomial σ K).coeff a =
      (if 0 = a then 1 else 0) - (if Finsupp.single p 1 = a then 1 else 0) -
        (if Finsupp.single q 1 + Finsupp.single r 1 = a then 1 else 0) := by
  rw [XX, X_eq, coeff_sub, coeff_sub, coeff_one, coeff_monomial, coeff_monomial]

theorem ex1_b [Fintype σ] :
    Module.finrank ℚ (spanSupp fun _ : Unit => (1 - X p - X q * X r : MvPolynomial σ K)) ≤ 2 := by
  apply finrank_le_two (Pi.single p (1 : ℚ)) (Pi.single q (1 : ℚ) + Pi.single r (1 : ℚ))
  rw [spanSupp, Submodule.span_le]
  intro w hw
  obtain ⟨_, a, ha, rfl⟩ := Set.mem_iUnion.mp hw
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_ex1] at ha
  by_cases h0 : a = 0
  · rw [h0, vec_zero]
    exact Submodule.zero_mem _
  by_cases h1 : a = Finsupp.single p 1
  · rw [h1, vec_single]
    exact Submodule.subset_span ⟨0, by simp⟩
  by_cases h2 : a = Finsupp.single q 1 + Finsupp.single r 1
  · rw [h2, vec_add, vec_single, vec_single]
    exact Submodule.subset_span ⟨1, by simp⟩
  exfalso
  apply ha
  rw [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
  ring

theorem ex1_not_a (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ AtMostTwo fun _ : Unit => (1 - X p - X q * X r : MvPolynomial σ K) := by
  rintro ⟨u, v, h⟩
  have n1 : (Finsupp.single q 1 + Finsupp.single r 1 : σ →₀ ℕ) ≠ Finsupp.single p 1 :=
    ne_at q (by simp [Finsupp.single_apply, hpq, hqr, Ne.symm hqr])
  have n2 : (0 : σ →₀ ℕ) ≠ Finsupp.single p 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have n3 : (0 : σ →₀ ℕ) ≠ Finsupp.single q 1 + Finsupp.single r 1 :=
    Ne.symm (ne_at q (by simp [Finsupp.single_apply, hqr, Ne.symm hqr]))
  have n4 : (Finsupp.single p 1 : σ →₀ ℕ) ≠ Finsupp.single q 1 + Finsupp.single r 1 := n1.symm
  have m1 : Finsupp.single p 1 ∈ (1 - X p - X q * X r : MvPolynomial σ K).support := by
    rw [MvPolynomial.mem_support_iff, coeff_ex1, ite_eq_right n2, ite_eq_left rfl, ite_eq_right n1]
    norm_num
  have m2 : Finsupp.single q 1 + Finsupp.single r 1 ∈
      (1 - X p - X q * X r : MvPolynomial σ K).support := by
    rw [MvPolynomial.mem_support_iff, coeff_ex1, ite_eq_right n3, ite_eq_right n4, ite_eq_left rfl]
    norm_num
  have hp := h () _ m1 p (by simp)
  have hq := h () _ m2 q (by simp [Finsupp.single_apply, hqr, Ne.symm hqr])
  have hr := h () _ m2 r (by simp [Finsupp.single_apply, hqr, Ne.symm hqr])
  clear m1 m2 n1 n2 n3 n4 h
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp_all

end Ex1

/-! ### Example 2: `X_t (1 - X_p - X_q)` satisfies (c) but not (b) -/

section Ex2

variable (t p q : σ)

theorem coeff_ex2 (a : σ →₀ ℕ) :
    (X t * (1 - X p - X q) : MvPolynomial σ K).coeff a =
      (if Finsupp.single t 1 = a then 1 else 0) -
        (if Finsupp.single t 1 + Finsupp.single p 1 = a then 1 else 0) -
        (if Finsupp.single t 1 + Finsupp.single q 1 = a then 1 else 0) := by
  rw [mul_sub, mul_sub, mul_one, XX, XX, X_eq, coeff_sub, coeff_sub, coeff_monomial,
    coeff_monomial, coeff_monomial]

theorem ex2_c [Fintype σ] :
    Module.finrank ℚ (Width.diffSpan (X t * (1 - X p - X q) : MvPolynomial σ K)) ≤ 2 := by
  apply finrank_le_two (Pi.single p (1 : ℚ)) (Pi.single q (1 : ℚ))
  set W := Submodule.span ℚ (Set.range ![(Pi.single p (1 : ℚ) : σ → ℚ), Pi.single q 1])
  have key : ∀ a ∈ (X t * (1 - X p - X q) : MvPolynomial σ K).support,
      ∃ w ∈ W, Width.vec a = Pi.single t 1 + w := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_ex2] at ha
    by_cases h1 : a = Finsupp.single t 1
    · exact ⟨0, W.zero_mem, by rw [h1, vec_single, add_zero]⟩
    by_cases h2 : a = Finsupp.single t 1 + Finsupp.single p 1
    · exact ⟨Pi.single p 1, Submodule.subset_span ⟨0, by simp⟩,
        by rw [h2, vec_add, vec_single, vec_single]⟩
    by_cases h3 : a = Finsupp.single t 1 + Finsupp.single q 1
    · exact ⟨Pi.single q 1, Submodule.subset_span ⟨1, by simp⟩,
        by rw [h3, vec_add, vec_single, vec_single]⟩
    exfalso
    apply ha
    rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h3)]
    ring
  rw [Width.diffSpan, Submodule.span_le]
  rintro v ⟨x, hx, y, hy, rfl⟩
  obtain ⟨w, hw, ex⟩ := key x hx
  obtain ⟨w', hw', ey⟩ := key y hy
  rw [ex, ey, add_sub_add_left_eq_sub]
  exact W.sub_mem hw hw'

theorem ex2_not_b [Fintype σ] (htp : t ≠ p) (htq : t ≠ q) (hpq : p ≠ q) :
    2 < Module.finrank ℚ (spanSupp fun _ : Unit => (X t * (1 - X p - X q) : MvPolynomial σ K)) := by
  have inj : Function.Injective ![t, p, q] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have n1 : (Finsupp.single t 1 + Finsupp.single p 1 : σ →₀ ℕ) ≠ Finsupp.single t 1 :=
    ne_at p (by simp [Finsupp.single_apply, htp])
  have n2 : (Finsupp.single t 1 + Finsupp.single q 1 : σ →₀ ℕ) ≠ Finsupp.single t 1 :=
    ne_at q (by simp [Finsupp.single_apply, htq])
  have n3 : (Finsupp.single t 1 + Finsupp.single q 1 : σ →₀ ℕ) ≠
      Finsupp.single t 1 + Finsupp.single p 1 :=
    ne_at q (by simp [Finsupp.single_apply, htq, hpq])
  have m0 : Finsupp.single t 1 ∈ (X t * (1 - X p - X q) : MvPolynomial σ K).support := by
    rw [MvPolynomial.mem_support_iff, coeff_ex2, ite_eq_left rfl, ite_eq_right n1, ite_eq_right n2]
    norm_num
  have m1 : Finsupp.single t 1 + Finsupp.single p 1 ∈
      (X t * (1 - X p - X q) : MvPolynomial σ K).support := by
    rw [MvPolynomial.mem_support_iff, coeff_ex2, ite_eq_right n1.symm, ite_eq_left rfl,
        ite_eq_right n3]
    norm_num
  have m2 : Finsupp.single t 1 + Finsupp.single q 1 ∈
      (X t * (1 - X p - X q) : MvPolynomial σ K).support := by
    rw [MvPolynomial.mem_support_iff, coeff_ex2, ite_eq_right n2.symm, ite_eq_right n3.symm,
        ite_eq_left rfl]
    norm_num
  set W := spanSupp fun _ : Unit => (X t * (1 - X p - X q) : MvPolynomial σ K)
  have mem (a : σ →₀ ℕ) (ha : a ∈ (X t * (1 - X p - X q) : MvPolynomial σ K).support) :
      Width.vec a ∈ W :=
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨(), a, ha, rfl⟩)
  have et : Pi.single t (1 : ℚ) ∈ W := by
    rw [← vec_single]
    exact mem _ m0
  have ep : Pi.single p (1 : ℚ) ∈ W := by
    have h := W.sub_mem (mem _ m1) et
    rwa [vec_add, vec_single, vec_single, add_sub_cancel_left] at h
  have eqq : Pi.single q (1 : ℚ) ∈ W := by
    have h := W.sub_mem (mem _ m2) et
    rwa [vec_add, vec_single, vec_single, add_sub_cancel_left] at h
  have := le_finrank (W := W) ![t, p, q] inj fun i => by
    fin_cases i
    · exact et
    · exact ep
    · exact eqq
  omega

end Ex2

/-! ### Example 3: `(1 - X_p - X_q)(1 - X_r - X_t)` does not satisfy (c) -/

section Ex3

variable (p q : σ)

theorem coeff_lin (a : σ →₀ ℕ) :
    (1 - X p - X q : MvPolynomial σ K).coeff a =
      (if 0 = a then 1 else 0) - (if Finsupp.single p 1 = a then 1 else 0) -
        (if Finsupp.single q 1 = a then 1 else 0) := by
  rw [X_eq, X_eq, coeff_sub, coeff_sub, coeff_one, coeff_monomial, coeff_monomial]

theorem lin_constant : constantCoeff (1 - X p - X q : MvPolynomial σ K) ≠ 0 := by
  simp

theorem mem_lin_left (hpq : p ≠ q) :
    Finsupp.single p 1 ∈ (1 - X p - X q : MvPolynomial σ K).support := by
  have n0 : (0 : σ →₀ ℕ) ≠ Finsupp.single p 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have n1 : (Finsupp.single q 1 : σ →₀ ℕ) ≠ Finsupp.single p 1 :=
    ne_at p (by simp [Finsupp.single_apply, hpq])
  rw [MvPolynomial.mem_support_iff, coeff_lin, ite_eq_right n0, ite_eq_left rfl, ite_eq_right n1]
  norm_num

theorem mem_lin_right (hpq : p ≠ q) :
    Finsupp.single q 1 ∈ (1 - X p - X q : MvPolynomial σ K).support := by
  have n0 : (0 : σ →₀ ℕ) ≠ Finsupp.single q 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have n1 : (Finsupp.single p 1 : σ →₀ ℕ) ≠ Finsupp.single q 1 :=
    ne_at q (by simp [Finsupp.single_apply, hpq])
  rw [MvPolynomial.mem_support_iff, coeff_lin, ite_eq_right n0, ite_eq_right n1, ite_eq_left rfl]
  norm_num

/-- `dim span supp (1 - X_p - X_q) ≤ 2`. -/
theorem lin_b [Fintype σ] :
    Module.finrank ℚ (spanSupp fun _ : Unit => (1 - X p - X q : MvPolynomial σ K)) ≤ 2 := by
  apply finrank_le_two (Pi.single p (1 : ℚ)) (Pi.single q (1 : ℚ))
  rw [spanSupp, Submodule.span_le]
  intro w hw
  obtain ⟨_, a, ha, rfl⟩ := Set.mem_iUnion.mp hw
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_lin] at ha
  by_cases h0 : a = 0
  · rw [h0, vec_zero]
    exact Submodule.zero_mem _
  by_cases h1 : a = Finsupp.single p 1
  · rw [h1, vec_single]
    exact Submodule.subset_span ⟨0, by simp⟩
  by_cases h2 : a = Finsupp.single q 1
  · rw [h2, vec_single]
    exact Submodule.subset_span ⟨1, by simp⟩
  exfalso
  apply ha
  rw [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
  ring

variable (r t : σ)

/-- The third example violates (c): the exponent differences of
`(1 - X_p - X_q)(1 - X_r - X_t)` span four dimensions (at least four; by Lemma `width`,
both factors contribute their supports). -/
theorem ex3_not_c [Fintype σ] (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r)
    (hqt : q ≠ t) (hrt : r ≠ t) :
    4 ≤ Module.finrank ℚ
      (Width.diffSpan ((1 - X p - X q) * (1 - X r - X t) : MvPolynomial σ K)) := by
  have inj : Function.Injective ![p, q, r, t] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hP : ((1 - X p - X q) * (1 - X r - X t) : MvPolynomial σ K) ≠ 0 :=
    mul_ne_zero (fun h => lin_constant (K := K) p q (by rw [h, map_zero]))
      (fun h => lin_constant (K := K) r t (by rw [h, map_zero]))
  have left (a : σ →₀ ℕ) (ha : a ∈ (1 - X p - X q : MvPolynomial σ K).support) :
      Width.vec a ∈ Width.diffSpan ((1 - X p - X q) * (1 - X r - X t) : MvPolynomial σ K) :=
    Width.mem_diffSpan_of_dvd hP (dvd_mul_right _ _) (lin_constant p q) ha
  have right (a : σ →₀ ℕ) (ha : a ∈ (1 - X r - X t : MvPolynomial σ K).support) :
      Width.vec a ∈ Width.diffSpan ((1 - X p - X q) * (1 - X r - X t) : MvPolynomial σ K) :=
    Width.mem_diffSpan_of_dvd hP (dvd_mul_left _ _) (lin_constant r t) ha
  refine le_finrank ![p, q, r, t] inj fun i => ?_
  fin_cases i
  · rw [← vec_single]; exact left _ (mem_lin_left p q hpq)
  · rw [← vec_single]; exact left _ (mem_lin_right p q hpq)
  · rw [← vec_single]; exact right _ (mem_lin_left r t hrt)
  · rw [← vec_single]; exact right _ (mem_lin_right r t hrt)

/-- The divisor `Δ = 1 - X_p - X_q` of the third example: it divides the operator, has
nonzero constant term and `dim span supp Δ ≤ 2`. -/
theorem ex3_delta [Fintype σ] :
    (1 - X p - X q : MvPolynomial σ K) ∣ (1 - X p - X q) * (1 - X r - X t) ∧
      constantCoeff (1 - X p - X q : MvPolynomial σ K) ≠ 0 ∧
      Module.finrank ℚ (spanSupp fun _ : Unit => (1 - X p - X q : MvPolynomial σ K)) ≤ 2 :=
  ⟨dvd_mul_right _ _, lin_constant p q, lin_b p q⟩

end Ex3

end

end CandidateI.FourExamples
