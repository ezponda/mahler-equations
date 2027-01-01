import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Lemma `gaplemma` of Article I-R9 (a Taylor gap at several places), both parts

Part (1) is local: it holds in every complete normed field `F` receiving `E` (in particular in
every completion `E_v`), with `c_v = Σ_{j ≥ 0} (1+j)^C e^{-λ j}` (`cInf`, any `F`, the printed
constant at infinite places) and, when `F` is ultrametric, with
`c_v = sup_{j ≥ 0} (1+j)^C e^{-λ j}` (`cFin`, the printed constant at finite places).

Part (2) is the product formula. The printed normalization `n_v log|x|_v` is written with
Mathlib's places: at an infinite place `w`, `n_v log|x|_v = mult(w) log w(x) / [E:ℚ]`
(`nlogInf`); at a finite place, Mathlib's `w(x)` is `|x|_v^{[E_v:ℚ_p]}`, so
`n_v log|x|_v = log w(x) / [E:ℚ]` (`nlogFin`). A finite set `Σ` of places is a pair of
finite sets of infinite and finite places.
-/

set_option autoImplicit false
open Real Finset

namespace CandidateI.Thin.Arith
noncomputable section

/-- The printed `c_v` at an infinite place: `Σ_{j ≥ 0} (1+j)^C e^{-λ j}`. -/
def cInf (C lam : ℝ) : ℝ := ∑' j : ℕ, (1 + (j : ℝ)) ^ C * exp (-lam * j)

/-- The printed `c_v` at a finite place: `sup_{j ≥ 0} (1+j)^C e^{-λ j}`. -/
def cFin (C lam : ℝ) : ℝ := ⨆ j : ℕ, (1 + (j : ℝ)) ^ C * exp (-lam * j)

theorem summable_weight (C : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Summable fun j : ℕ => (1 + (j : ℝ)) ^ C * exp (-lam * j) := by
  set m := ⌈C⌉₊
  have h0 := summable_pow_mul_exp_neg_nat_mul m hlam
  have h1 := (summable_nat_add_iff 1).mpr h0
  have h2 : Summable fun j : ℕ => (1 + (j : ℝ)) ^ m * exp (-lam * j) := by
    refine (h1.mul_left (exp lam)).congr fun j => ?_
    push_cast
    have e : exp (-lam * ((j : ℝ) + 1)) = exp (-lam * j) * exp (-lam) := by
      rw [← exp_add]
      ring_nf
    have one : exp lam * exp (-lam) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [e, add_comm (j : ℝ) 1]
    linear_combination ((1 + (j : ℝ)) ^ m * exp (-lam * j)) * one
  refine h2.of_nonneg_of_le (fun j => by positivity) fun j => ?_
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (Nat.le_ceil C)

theorem cInf_nonneg (C : ℝ) (lam : ℝ) : 0 ≤ cInf C lam :=
  tsum_nonneg fun j => by positivity

theorem weight_le_cFin (C : ℝ) {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    (1 + (j : ℝ)) ^ C * exp (-lam * j) ≤ cFin C lam := by
  unfold cFin
  refine le_ciSup (f := fun j : ℕ => (1 + (j : ℝ)) ^ C * exp (-lam * j)) ⟨cInf C lam, ?_⟩ j
  rintro _ ⟨i, rfl⟩
  exact (summable_weight C hlam).le_tsum i fun _ _ => by positivity

theorem cFin_le_cInf (C : ℝ) {lam : ℝ} (hlam : 0 < lam) : cFin C lam ≤ cInf C lam :=
  ciSup_le fun i => (summable_weight C hlam).le_tsum i fun _ _ => by positivity

variable {F : Type*} [NormedField F] [CompleteSpace F]

/-- The number `δ = Σ_{n ≤ k} z_n a^{n-k}` of Lemma `gaplemma`. -/
def gapDelta (z : ℕ → F) (a : F) (k : ℕ) : F := ∑ n ∈ range (k + 1), z n * (a ^ (k - n))⁻¹

omit [CompleteSpace F] in
/-- One term of the tail `Σ_j z_{k+G+j} a^{G+j}`. -/
theorem tail_term_bound {a : F} {lam : ℝ} (ha : ‖a‖ = exp (-lam)) (z : ℕ → F) (k G : ℕ)
    {C B : ℝ} (hC : 0 ≤ C) (bound : ∀ n, k + G ≤ n → ‖z n‖ ≤ B * (2 + (n : ℝ)) ^ C) (j : ℕ) :
    ‖z (k + G + j) * a ^ (G + j)‖ ≤
      B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G) *
        ((1 + (j : ℝ)) ^ C * exp (-lam * j)) := by
  have hz := bound (k + G + j) (by omega)
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans hz
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have le : (2 + ((k + G + j : ℕ) : ℝ)) ≤ (2 + (k : ℝ)) * (1 + G) * (1 + j) := by
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg hk hG, mul_nonneg hk hj, mul_nonneg hG hj,
      mul_nonneg (mul_nonneg hk hG) hj]
  have hp : (2 + ((k + G + j : ℕ) : ℝ)) ^ C ≤ ((2 + (k : ℝ)) * (1 + G)) ^ C * (1 + (j : ℝ)) ^ C := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) le hC
  have hn : ‖a ^ (G + j)‖ = exp (-lam * G) * exp (-lam * j) := by
    rw [norm_pow, ha, ← exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [norm_mul, hn]
  calc ‖z (k + G + j)‖ * (exp (-lam * G) * exp (-lam * j))
      ≤ B * (((2 + (k : ℝ)) * (1 + G)) ^ C * (1 + (j : ℝ)) ^ C) *
          (exp (-lam * G) * exp (-lam * j)) := by
        refine mul_le_mul_of_nonneg_right (hz.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hp hB
    _ = _ := by ring

/-- The identity `a^{-k} Z(a) - δ = Σ_{j ≥ 0} z_{k+G+j} a^{G+j}` and summability. -/
theorem gap_identity {a : F} {lam : ℝ} (hlam : 0 < lam) (ha : ‖a‖ = exp (-lam)) (z : ℕ → F)
    (k G : ℕ) (hG : 1 ≤ G) (gap : ∀ n, k < n → n < k + G → z n = 0) {C B : ℝ} (hC : 0 ≤ C)
    (bound : ∀ n, k + G ≤ n → ‖z n‖ ≤ B * (2 + (n : ℝ)) ^ C) :
    Summable (fun n => z n * a ^ n) ∧ Summable (fun j => z (k + G + j) * a ^ (G + j)) ∧
      (a ^ k)⁻¹ * ∑' n, z n * a ^ n - gapDelta z a k =
        ∑' j, z (k + G + j) * a ^ (G + j) := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    exact (exp_pos _).ne' ha.symm
  have tail : Summable (fun j => z (k + G + j) * a ^ (G + j)) :=
    Summable.of_norm_bounded ((summable_weight C hlam).mul_left
      (B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G)))
      (tail_term_bound ha z k G hC bound)
  have shift : (fun j => z (j + (k + G)) * a ^ (j + (k + G))) =
      fun j => a ^ k * (z (k + G + j) * a ^ (G + j)) := by
    funext j
    rw [show j + (k + G) = k + G + j by omega, show k + G + j = k + (G + j) by omega, pow_add]
    ring
  have full : Summable (fun n => z n * a ^ n) := by
    refine (summable_nat_add_iff (k + G)).mp ?_
    rw [shift]
    exact tail.mul_left _
  refine ⟨full, tail, ?_⟩
  rw [← full.sum_add_tsum_nat_add (k + G), shift, tsum_mul_left, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k ha0), one_mul]
  have pre : (a ^ k)⁻¹ * ∑ i ∈ range (k + G), z i * a ^ i = gapDelta z a k := by
    rw [gapDelta, ← Finset.sum_subset (range_subset_range.mpr (by omega : k + 1 ≤ k + G))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hk : a ^ k = a ^ (k - n) * a ^ n := by rw [← pow_add, Nat.sub_add_cancel hn']
      rw [hk, mul_inv, mul_comm (z n), ← mul_assoc, mul_assoc _ _ (a ^ n),
        inv_mul_cancel₀ (pow_ne_zero n ha0), mul_one, mul_comm]
    · intro n hn hn'
      have h1 : n < k + G := Finset.mem_range.mp hn
      have h2 : k < n := by
        by_contra h
        exact hn' (Finset.mem_range.mpr (by omega))
      rw [gap n h2 h1, zero_mul]
  rw [pre]
  ring

/-- **Lemma `gaplemma`(1)**, any place (constant `c_v = Σ_j (1+j)^C e^{-λ j}`). -/
theorem gaplemma_one {a : F} {lam : ℝ} (hlam : 0 < lam) (ha : ‖a‖ = exp (-lam)) (z : ℕ → F)
    (k G : ℕ) (hG : 1 ≤ G) (gap : ∀ n, k < n → n < k + G → z n = 0) {C B : ℝ} (hC : 0 ≤ C)
    (bound : ∀ n, k + G ≤ n → ‖z n‖ ≤ B * (2 + (n : ℝ)) ^ C) :
    Summable (fun n => z n * a ^ n) ∧
      ‖(a ^ k)⁻¹ * ∑' n, z n * a ^ n - gapDelta z a k‖ ≤
        cInf C lam * B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G) := by
  obtain ⟨full, _, eq⟩ := gap_identity hlam ha z k G hG gap hC bound
  refine ⟨full, ?_⟩
  rw [eq]
  have hs := ((summable_weight C hlam).mul_left
    (B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G))).hasSum
  refine (tsum_of_norm_bounded hs (tail_term_bound ha z k G hC bound)).trans (le_of_eq ?_)
  rw [tsum_mul_left, cInf]
  ring

/-- **Lemma `gaplemma`(1)** at a finite (ultrametric) place, with the printed constant
`c_v = sup_j (1+j)^C e^{-λ j}`. -/
theorem gaplemma_one_ultra [IsUltrametricDist F] {a : F} {lam : ℝ} (hlam : 0 < lam)
    (ha : ‖a‖ = exp (-lam)) (z : ℕ → F) (k G : ℕ) (hG : 1 ≤ G)
    (gap : ∀ n, k < n → n < k + G → z n = 0) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (bound : ∀ n, k + G ≤ n → ‖z n‖ ≤ B * (2 + (n : ℝ)) ^ C) :
    Summable (fun n => z n * a ^ n) ∧
      ‖(a ^ k)⁻¹ * ∑' n, z n * a ^ n - gapDelta z a k‖ ≤
        cFin C lam * B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G) := by
  obtain ⟨full, _, eq⟩ := gap_identity hlam ha z k G hG gap hC bound
  refine ⟨full, ?_⟩
  rw [eq]
  have K0 : 0 ≤ B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G) := by positivity
  have c0 : 0 ≤ cFin C lam := Real.iSup_nonneg fun j => by positivity
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun j => ?_
  refine (tail_term_bound ha z k G hC bound j).trans ?_
  calc B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G) *
        ((1 + (j : ℝ)) ^ C * exp (-lam * j))
      ≤ B * ((2 + (k : ℝ)) * (1 + G)) ^ C * exp (-lam * G) * cFin C lam :=
        mul_le_mul_of_nonneg_left (weight_le_cFin C hlam j) K0
    _ = _ := by ring

/-! ### Part (2): the product formula over a finite set of places -/

open NumberField
open scoped Classical

variable {E : Type*} [Field E] [NumberField E]

/-- `n_v log|x|_v` at an infinite place. -/
def nlogInf (w : InfinitePlace E) (x : E) : ℝ :=
  (w.mult : ℝ) * Real.log (w x) / Module.finrank ℚ E

/-- `n_v log|x|_v` at a finite place (Mathlib's `w x` is `|x|_v^{[E_v:ℚ_p]}`). -/
def nlogFin (w : FinitePlace E) (x : E) : ℝ :=
  Real.log (w x) / Module.finrank ℚ E

/-- The product formula `Σ_v n_v log|x|_v = 0`, with the finite places outside `T` (where
`|x|_v = 1`) omitted. -/
theorem product_formula_log {x : E} (hx : x ≠ 0) (T : Finset (FinitePlace E))
    (hT : ∀ w : FinitePlace E, w x ≠ 1 → w ∈ T) :
    ∑ w, nlogInf w x + ∑ w ∈ T, nlogFin w x = 0 := by
  have pf := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => hT w hw)] at pf
  have hpos1 (w : InfinitePlace E) : 0 < w x ^ w.mult := pow_pos (InfinitePlace.pos_iff.mpr hx) _
  have hpos2 (w : FinitePlace E) : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log pf
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (hpos1 w).ne')
    (Finset.prod_ne_zero_iff.mpr fun w _ => (hpos2 w).ne'),
    Real.log_prod (fun w _ => (hpos1 w).ne'), Real.log_prod (fun w _ => (hpos2 w).ne')] at hl
  simp only [Real.log_pow] at hl
  unfold nlogInf nlogFin
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, hl, zero_div]

/-- **Lemma `gaplemma`(2)**: for `δ ≠ 0` and a finite set `Σ = Σ_∞ ∪ Σ_f` of places,
`Σ_{v ∈ Σ} n_v log|δ|_v^{-1} ≤ Σ_{v ∉ Σ} n_v log^+|δ|_v`. The sum over the finite places
outside `Σ_f` is a `finsum`; its support is finite (`finite_support_fin`). -/
theorem gaplemma_two (Si : Finset (InfinitePlace E)) (Sf : Finset (FinitePlace E)) {δ : E}
    (hδ : δ ≠ 0) :
    ∑ w ∈ Si, -nlogInf w δ + ∑ w ∈ Sf, -nlogFin w δ ≤
      ∑ w ∈ Siᶜ, max 0 (nlogInf w δ) +
        ∑ᶠ w : FinitePlace E, (if w ∈ Sf then 0 else max 0 (nlogFin w δ)) := by
  classical
  set A := (FinitePlace.hasFiniteMulSupport hδ).toFinset ∪ Sf with hAdef
  have hA (w : FinitePlace E) (hw : w δ ≠ 1) : w ∈ A :=
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hw)
  have pf := product_formula_log hδ A hA
  rw [← Finset.sum_add_sum_compl Si,
    ← Finset.sum_sdiff (Finset.subset_union_right : Sf ⊆ A)] at pf
  have fin : ∑ᶠ w : FinitePlace E, (if w ∈ Sf then 0 else max 0 (nlogFin w δ)) =
      ∑ w ∈ A \ Sf, max 0 (nlogFin w δ) := by
    rw [finsum_eq_sum_of_support_subset (s := A \ Sf)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [ite_eq_right fun h => absurd h (Finset.mem_sdiff.mp hw).2]
    · intro w hw
      rw [Function.mem_support] at hw
      by_cases hS : w ∈ Sf
      · exact absurd (ite_eq_left hS) hw
      · rw [ite_eq_right hS] at hw
        have h1 : w δ ≠ 1 := by
          intro h
          apply hw
          simp [nlogFin, h]
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hA w h1, hS⟩)
  rw [fin, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  have l1 : ∑ w ∈ Siᶜ, nlogInf w δ ≤ ∑ w ∈ Siᶜ, max 0 (nlogInf w δ) :=
    Finset.sum_le_sum fun w _ => le_max_right _ _
  have l2 : ∑ w ∈ A \ Sf, nlogFin w δ ≤ ∑ w ∈ A \ Sf, max 0 (nlogFin w δ) :=
    Finset.sum_le_sum fun w _ => le_max_right _ _
  linarith

/-- The finite places with `log^+|δ|_v ≠ 0` form a finite set. -/
theorem finite_support_fin {δ : E} (hδ : δ ≠ 0) :
    (Function.support fun w : FinitePlace E => max 0 (nlogFin w δ)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hδ).subset fun w hw => ?_
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h
  apply hw
  simp [nlogFin, h]

end

end CandidateI.Thin.Arith
