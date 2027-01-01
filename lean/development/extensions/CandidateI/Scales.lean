import CandidateI.Cramer
import CandidateI.Nested

/-!
# Lemma `thintiming`(i) for `m ≥ 2` (nested scales)

Article I-R9, Section 9 (`thinnest`), Lemma `thintiming`(i) for `m = n + 1 ≥ 2`,
with the printed constants `ℓ₀ = min(ω/2, τ/(8m), 1/4)`, `ϑ = 1/(8m)` and
`γ = ℓ₀ϑ^{m-2}/(64m)` and an explicit threshold `T₀(m, τ, ω, C₀)` (`threshold`).
Parts (ii) and (i) for `m = 1` are `CandidateI.Nested.persist` and
`CandidateI.Nested.one`.

The proof follows the printed one.

* `exists_cols`, `rep`, `transfer`, `coeff_last`: for a span `V` of rows and a
  set `J` of coordinates on which the projection of `V` is injective, the sum
  `Σ` restricted to `V` is `Σ_{i∈I} λ_i x_i` with `I ⊆ J`, the coefficients `λ`
  are obtained by Cramer's rule from any `ϱ` independent rows of `V`, and
  `λ_m = 1` when `e_m ∈ V` and `m ∈ I`.
* `upper`, `lower` (from `CandidateI.Timing.coeff_upper`, `coeff_lower`): the
  two determinant estimates, with the column divisors `D_i(⌈a'⌉)` given by
  nesting.
* `last_bound` (case `e_m ∈ V`) and `two_bound` (case `e_m ∉ V`, two children
  with the same span): the resulting inequalities between `log ϱ!`, `C₀` and
  the ends of the intervals.
* `tree`: the rank count along the binary tree of intervals of depth `m-1`,
  as an induction over all subintervals of a given length; the leaves have
  rank at least one and the root has rank `m`.
* `e_arith`, `n_arith`, `timing`: the numerical part.

The upper bounds `τ ≤ 1`, `ω ≤ 1`, `β_i ≤ 1` of the printed statement are not
used. Nesting and the logarithmic bound are only assumed for real times `≥ 1`.
-/

set_option autoImplicit false

namespace CandidateI.Scales

open Matrix Finset Module

/-! ### Coordinates on which a span projects injectively -/

section Linear

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ}

/-- Rows that stay independent after restriction to the coordinates in `J` have a
nonzero square minor with columns in `J`. -/
theorem exists_cols (y : κ → Fin m → ℚ) (J : Set (Fin m))
    (li : LinearIndependent ℚ (fun k => fun j : J => y k j)) :
    ∃ e : κ → Fin m, Function.Injective e ∧ (∀ k, e k ∈ J) ∧
      (Matrix.of fun k l => y k (e l)).det ≠ 0 := by
  classical
  let A : Matrix κ J ℚ := Matrix.of fun k j => y k j
  have rk : A.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_row]
    exact finrank_span_eq_card li
  have top : Submodule.span ℚ (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, rk, finrank_fintype_fun_eq_card]
  obtain ⟨κ', a, ainj, sp, li'⟩ := exists_linearIndependent' ℚ A.col
  have fin : Finite κ' := Finite.of_injective a ainj
  let _ : Fintype κ' := Fintype.ofFinite κ'
  have card : Fintype.card κ' = Fintype.card κ := by
    have h := (linearIndependent_iff_card_eq_finrank_span.mp li')
    rw [h]
    change finrank ℚ (Submodule.span ℚ (Set.range (A.col ∘ a))) = _
    rw [sp, top, finrank_top, finrank_fintype_fun_eq_card]
  let σ : κ ≃ κ' := Fintype.equivOfCardEq card.symm
  refine ⟨fun l => (a (σ l)).val, fun l l' h => σ.injective (ainj (Subtype.ext h)),
    fun l => (a (σ l)).property, ?_⟩
  have licol : LinearIndependent ℚ (Matrix.of fun k l => y k (a (σ l)).val).col := by
    have e : (Matrix.of fun k l => y k (a (σ l)).val).col = (A.col ∘ a) ∘ σ := by
      funext l k
      rfl
    rw [e]
    exact li'.comp σ σ.injective
  exact (isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp licol) |>.ne_zero

/-- The square matrix of the rows `y` in the coordinates `e`. -/
def minor (y : κ → Fin m → ℚ) (e : κ → Fin m) : Matrix κ κ ℚ := Matrix.of fun k l => y k (e l)

/-- The sums `Σ(y_k)` of the rows. -/
def sums (y : κ → Fin m → ℚ) : κ → ℚ := fun k => ∑ i, y k i

/-- The coefficients `λ` of `Σ` in the coordinates `e`, from the rows `y`. -/
noncomputable def coeffs (y : κ → Fin m → ℚ) (e : κ → Fin m) : κ → ℚ :=
  (minor y e)⁻¹ *ᵥ sums y

theorem minor_coeffs (y : κ → Fin m → ℚ) (e : κ → Fin m) (h : (minor y e).det ≠ 0) :
    minor y e *ᵥ coeffs y e = sums y := by
  rw [coeffs, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

/-- **Representation.** On the span of the rows, `Σ = Σ_l λ_l x_{e(l)}`. -/
theorem rep (y : κ → Fin m → ℚ) (e : κ → Fin m) (h : (minor y e).det ≠ 0)
    {v : Fin m → ℚ} (hv : v ∈ Submodule.span ℚ (Set.range y)) :
    ∑ i, v i = ∑ l, coeffs y e l * v (e l) := by
  let F : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun w => ∑ i, w i - ∑ l, coeffs y e l * w (e l)
      map_add' := fun w w' => by
        simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := fun c w => by
        have hl : ∀ l, coeffs y e l * (c * w (e l)) = c * (coeffs y e l * w (e l)) :=
          fun l => by ring
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hl, mul_sub, Finset.mul_sum] }
  have hk : ∀ k, F (y k) = 0 := by
    intro k
    have := congrFun (minor_coeffs y e h) k
    simp only [mulVec, dotProduct, minor, of_apply, sums] at this
    change ∑ i, y k i - ∑ l, coeffs y e l * y k (e l) = 0
    rw [← this]
    simp only [mul_comm]
    ring
  have le : Submodule.span ℚ (Set.range y) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hk k
  have := le hv
  rw [LinearMap.mem_ker] at this
  change ∑ i, v i - ∑ l, coeffs y e l * v (e l) = 0 at this
  linarith

/-- **Injectivity.** A vector of the span with zero coordinates `e(l)` is zero. -/
theorem inj (y : κ → Fin m → ℚ) (e : κ → Fin m) (h : (minor y e).det ≠ 0)
    {v : Fin m → ℚ} (hv : v ∈ Submodule.span ℚ (Set.range y)) (z : ∀ l, v (e l) = 0) : v = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  have hc : c ᵥ* minor y e = 0 := by
    funext l
    have := z l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa [vecMul, dotProduct, minor] using this
  have c0 : c = 0 := by
    have hinj := vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr h))
    exact hinj (show c ᵥ* minor y e = 0 ᵥ* minor y e by rw [hc, zero_vecMul])
  simp [c0]

/-- **Transfer to other rows.** Independent rows `z` in the span of `y` have a
nonzero minor in the same coordinates, and the same coefficients. -/
theorem transfer (y z : κ → Fin m → ℚ) (e : κ → Fin m) (h : (minor y e).det ≠ 0)
    (li : LinearIndependent ℚ z) (sub : ∀ k, z k ∈ Submodule.span ℚ (Set.range y)) :
    (minor z e).det ≠ 0 ∧ minor z e *ᵥ coeffs y e = sums z := by
  constructor
  · have rows : LinearIndependent ℚ (minor z e).row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have mem : (∑ k, c k • z k) ∈ Submodule.span ℚ (Set.range y) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (sub k)
      have zero := inj y e h mem fun l => by
        have := congrFun hc l
        simpa [minor, Matrix.row, Finset.sum_apply] using this
      exact (Fintype.linearIndependent_iff.mp li) c zero
    exact (isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp rows) |>.ne_zero
  · funext k
    have := rep y e h (sub k)
    simp only [mulVec, dotProduct, minor, of_apply, sums]
    rw [this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- If the last coordinate vector lies in the span, some coordinate `e(l₀)` is
the last one and its coefficient is `1`. -/
theorem coeff_last (y : κ → Fin (m + 1) → ℚ) (e : κ → Fin (m + 1)) (ei : Function.Injective e)
    (h : (minor y e).det ≠ 0) (hl : Pi.single (Fin.last m) 1 ∈ Submodule.span ℚ (Set.range y)) :
    ∃ l₀, e l₀ = Fin.last m ∧ coeffs y e l₀ = 1 := by
  have := rep y e h hl
  rw [Finset.sum_pi_single'] at this
  simp only [Finset.mem_univ, ite_true] at this
  by_cases hex : ∃ l₀, e l₀ = Fin.last m
  · obtain ⟨l₀, hl₀⟩ := hex
    refine ⟨l₀, hl₀, ?_⟩
    rw [Finset.sum_eq_single l₀] at this
    · rw [hl₀, Pi.single_eq_same, mul_one] at this
      exact this.symm
    · intro l _ hne
      rw [Pi.single_eq_of_ne (fun e' => hne (ei (e'.trans hl₀.symm))), mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ l₀) h'
  · simp only [not_exists] at hex
    rw [Finset.sum_eq_zero fun l _ => by rw [Pi.single_eq_of_ne (hex l), mul_zero]] at this
    exact absurd this one_ne_zero

end Linear

/-! ### Rows of integers at integer times: the two determinant bounds -/

section Rows

open Real

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- The row of time `t`, read in `ℚ^m`. -/
def X (x : ℤ → Fin (n + 1) → ℤ) (t : ℤ) : Fin (n + 1) → ℚ := fun i => (x t i : ℚ)

omit [DecidableEq κ] in
theorem real_system (x : ℤ → Fin (n + 1) → ℤ) (t : κ → ℤ) (e : κ → Fin (n + 1)) (c : κ → ℚ)
    (h : minor (fun k => X x (t k)) e *ᵥ c = sums (fun k => X x (t k))) :
    (Matrix.of fun k l => x (t k) (e l)).map (Int.cast : ℤ → ℝ) *ᵥ (fun l => (c l : ℝ)) =
      fun k => ((∑ i, x (t k) i : ℤ) : ℝ) := by
  funext k
  have hk := congrArg (Rat.cast : ℚ → ℝ) (congrFun h k)
  simp only [mulVec, dotProduct, minor, of_apply, sums, X] at hk
  simp only [mulVec, dotProduct, map_apply, of_apply]
  push_cast at hk ⊢
  exact hk

theorem det_ne_zero (x : ℤ → Fin (n + 1) → ℤ) (t : κ → ℤ) (e : κ → Fin (n + 1))
    (h : (minor (fun k => X x (t k)) e).det ≠ 0) :
    (Matrix.of fun k l => x (t k) (e l)).det ≠ 0 := by
  intro z
  apply h
  have : minor (fun k => X x (t k)) e = (Matrix.of fun k l => x (t k) (e l)).map (Int.cast : ℤ → ℚ) := by
    ext k l
    rfl
  have c : (((Matrix.of fun k l => x (t k) (e l)).det : ℤ) : ℚ) =
      ((Matrix.of fun k l => x (t k) (e l)).map (Int.cast : ℤ → ℚ)).det :=
    (Int.castRingHom ℚ).map_det _
  rw [this, ← c, z, Int.cast_zero]

variable (D : Fin (n + 1) → ℝ → ℕ)

/-- Column divisors: the divisor at the left end `a` of the times divides every
entry of the column (nested divisors). -/
theorem col_dvd (nest : ∀ i s s', 1 ≤ s → s ≤ s' → D i s ∣ D i s') (x : ℤ → Fin (n + 1) → ℤ)
    {γ : ℝ} {a : ℝ} (ha : 1 ≤ a) {t : ℤ} (ht : a ≤ t) (bad : Nested.BadRow D γ t (x t))
    (i : Fin (n + 1)) : ((D i (⌈a⌉ : ℝ) : ℕ) : ℤ) ∣ x t i := by
  have le : ((⌈a⌉ : ℤ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Int.ceil_le.mpr ht
  have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := ha.trans (Int.le_ceil a)
  exact (Int.natCast_dvd_natCast.mpr (nest i _ _ one le)).trans (bad.1 i)

theorem entry_le (x : ℤ → Fin (n + 1) → ℤ) {γ B : ℝ} (hγ : 0 ≤ γ) {t : ℤ} (ht : (t : ℝ) ≤ B)
    (bad : Nested.BadRow D γ t (x t)) (i : Fin (n + 1)) :
    |(x t i : ℝ)| ≤ exp ((1 + γ) * B) :=
  (bad.2.1 i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith)))

theorem sum_le (x : ℤ → Fin (n + 1) → ℤ) {γ B : ℝ} (hγ : 0 ≤ γ) {t : ℤ} (ht : (t : ℝ) ≤ B)
    (bad : Nested.BadRow D γ t (x t)) :
    |((∑ i, x t i : ℤ) : ℝ)| ≤ exp (γ * B) :=
  bad.2.2.2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hγ))

/-- **Upper bound for a coefficient**, from rows at times in `[b, B]`. -/
theorem upper (nest : ∀ i s s', 1 ≤ s → s ≤ s' → D i s ∣ D i s') (x : ℤ → Fin (n + 1) → ℤ)
    (t : κ → ℤ) (e : κ → Fin (n + 1)) (c : κ → ℚ)
    (hdet : (minor (fun k => X x (t k)) e).det ≠ 0)
    (hsys : minor (fun k => X x (t k)) e *ᵥ c = sums (fun k => X x (t k)))
    {γ b B : ℝ} (hγ : 0 ≤ γ) (hb : 1 ≤ b) (ht : ∀ k, b ≤ t k ∧ (t k : ℝ) ≤ B)
    (bad : ∀ k, Nested.BadRow D γ (t k) (x (t k))) (j : κ) :
    (∏ l, ((D (e l) (⌈b⌉ : ℝ) : ℕ) : ℝ)) * |(c j : ℝ)| ≤
      (Fintype.card κ).factorial * (exp (γ * B) * exp ((1 + γ) * B) ^ (Fintype.card κ - 1)) := by
  have h := Timing.coeff_upper (Matrix.of fun k l => x (t k) (e l)) (fun k => ∑ i, x (t k) i)
    (fun l => ((D (e l) (⌈b⌉ : ℝ) : ℕ) : ℤ)) (fun _ => exp ((1 + γ) * B)) (exp (γ * B))
    (fun k l => col_dvd D nest x hb (ht k).1 (bad k) (e l))
    (fun k l => entry_le D x hγ (ht k).2 (bad k) (e l))
    (fun k => sum_le D x hγ (ht k).2 (bad k)) (det_ne_zero x t e hdet) (fun l => (c l : ℝ))
    (real_system x t e c hsys) j
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ] at h
  have e1 : |((∏ l, ((D (e l) (⌈b⌉ : ℝ) : ℕ) : ℤ) : ℤ) : ℝ)| = ∏ l, ((D (e l) (⌈b⌉ : ℝ) : ℕ) : ℝ) := by
    push_cast
    exact abs_of_nonneg (Finset.prod_nonneg fun l _ => Nat.cast_nonneg _)
  rw [e1] at h
  exact h

/-- **Lower bound for a nonzero coefficient**, from rows at times in `[a, B]`. -/
theorem lower (nest : ∀ i s s', 1 ≤ s → s ≤ s' → D i s ∣ D i s') (x : ℤ → Fin (n + 1) → ℤ)
    (t : κ → ℤ) (e : κ → Fin (n + 1)) (c : κ → ℚ)
    (hdet : (minor (fun k => X x (t k)) e).det ≠ 0)
    (hsys : minor (fun k => X x (t k)) e *ᵥ c = sums (fun k => X x (t k)))
    {γ a B : ℝ} (hγ : 0 ≤ γ) (ha : 1 ≤ a) (ht : ∀ k, a ≤ t k ∧ (t k : ℝ) ≤ B)
    (bad : ∀ k, Nested.BadRow D γ (t k) (x (t k))) (j : κ) (hj : c j ≠ 0) :
    ∏ l ∈ univ.erase j, ((D (e l) (⌈a⌉ : ℝ) : ℕ) : ℝ) ≤
      (Fintype.card κ).factorial * exp ((1 + γ) * B) ^ Fintype.card κ * |(c j : ℝ)| := by
  have h := Timing.coeff_lower (Matrix.of fun k l => x (t k) (e l)) (fun k => ∑ i, x (t k) i)
    (fun l => ((D (e l) (⌈a⌉ : ℝ) : ℕ) : ℤ)) (fun _ => exp ((1 + γ) * B))
    (fun k l => col_dvd D nest x ha (ht k).1 (bad k) (e l))
    (fun k l => entry_le D x hγ (ht k).2 (bad k) (e l))
    (det_ne_zero x t e hdet) (fun l => (c l : ℝ)) (real_system x t e c hsys) j
    (by exact_mod_cast hj)
  rw [Finset.prod_const, Finset.card_univ] at h
  have e1 : |((∏ l ∈ univ.erase j, ((D (e l) (⌈a⌉ : ℝ) : ℕ) : ℤ) : ℤ) : ℝ)| =
      ∏ l ∈ univ.erase j, ((D (e l) (⌈a⌉ : ℝ) : ℕ) : ℝ) := by
    push_cast
    exact abs_of_nonneg (Finset.prod_nonneg fun l _ => Nat.cast_nonneg _)
  rw [e1] at h
  exact h

/-! ### Logarithmic forms of the two bounds -/

variable {β : Fin (n + 1) → ℝ} {C₀ : ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem log_prod_ge (pos : ∀ i s, 1 ≤ s → 0 < D i s)
    (low : ∀ i s, 1 ≤ s → β i * s - C₀ ≤ Real.log (D i s))
    (e : κ → Fin (n + 1)) (s : Finset κ) {q a : ℝ} (hq : 0 ≤ q) (ha : 1 ≤ a)
    (hβ : ∀ l ∈ s, q ≤ β (e l)) :
    s.card * (q * a - C₀) ≤ Real.log (∏ l ∈ s, ((D (e l) (⌈a⌉ : ℝ) : ℕ) : ℝ)) := by
  have ca : a ≤ ((⌈a⌉ : ℤ) : ℝ) := Int.le_ceil a
  have c1 : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := ha.trans ca
  rw [Real.log_prod fun l _ => by exact_mod_cast (pos (e l) _ c1).ne']
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l hl => ?_
  have h1 := low (e l) _ c1
  have h2 : q * a ≤ β (e l) * ((⌈a⌉ : ℤ) : ℝ) :=
    (mul_le_mul_of_nonneg_left ca hq).trans
      (mul_le_mul_of_nonneg_right (hβ l hl) (by linarith))
  linarith

theorem log_bound {P K E : ℝ} (hP : 0 < P) (hK : 0 < K) (h : P ≤ K * Real.exp E) :
    Real.log P ≤ Real.log K + E := by
  have := Real.log_le_log hP h
  rwa [Real.log_mul hK.ne' (Real.exp_pos E).ne', Real.log_exp] at this

end Rows

/-! ### Spans of the rows over intervals of times -/

section Spans

open Real

variable {n : ℕ}

/-- The integer times in `[a, a + L]`. -/
noncomputable def times (a L : ℝ) : Finset ℤ := Finset.Icc ⌈a⌉ ⌊a + L⌋

theorem mem_times {a L : ℝ} {t : ℤ} : t ∈ times a L ↔ a ≤ t ∧ (t : ℝ) ≤ a + L := by
  simp only [times, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- The span of the rows at the integer times of `[a, a + L]`. -/
def span (x : ℤ → Fin (n + 1) → ℤ) (a L : ℝ) : Submodule ℚ (Fin (n + 1) → ℚ) :=
  Submodule.span ℚ (X x '' (times a L : Set ℤ))

theorem span_mono (x : ℤ → Fin (n + 1) → ℤ) {a L a' L' : ℝ} (h1 : a' ≤ a) (h2 : a + L ≤ a' + L') :
    span x a L ≤ span x a' L' := by
  refine Submodule.span_mono (Set.image_mono fun t ht => ?_)
  rw [Finset.mem_coe, mem_times] at ht ⊢
  exact ⟨h1.trans ht.1, ht.2.trans h2⟩

/-- A basis of the span made of rows at times of the interval. -/
theorem exists_basis (x : ℤ → Fin (n + 1) → ℤ) (a L : ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (t : κ → ℤ),
      (∀ k, t k ∈ times a L) ∧ LinearIndependent ℚ (fun k => X x (t k)) ∧
      Submodule.span ℚ (Set.range fun k => X x (t k)) = span x a L ∧
      Fintype.card κ = finrank ℚ (span x a L) := by
  classical
  let v : {t // t ∈ times a L} → Fin (n + 1) → ℚ := fun s => X x s.val
  obtain ⟨κ, f, finj, sp, li⟩ := exists_linearIndependent' ℚ v
  have : Finite κ := Finite.of_injective f finj
  let _ : Fintype κ := Fintype.ofFinite κ
  have hr : Set.range v = X x '' (times a L : Set ℤ) := by
    ext w
    simp only [v, Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  have hsp : Submodule.span ℚ (Set.range fun k => X x (f k).val) = span x a L := by
    change Submodule.span ℚ (Set.range (v ∘ f)) = _
    rw [sp, hr]
    rfl
  refine ⟨κ, inferInstance, inferInstance, fun k => (f k).val, fun k => (f k).property, li, hsp, ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span.mp li]
  change finrank ℚ (Submodule.span ℚ (Set.range fun k => X x (f k).val)) = _
  rw [hsp]

theorem finrank_le (x : ℤ → Fin (n + 1) → ℤ) (a L : ℝ) : finrank ℚ (span x a L) ≤ n + 1 := by
  have := Submodule.finrank_le (span x a L)
  rwa [finrank_fintype_fun_eq_card, Fintype.card_fin] at this

/-! ### The two cases of the proof -/

/-- The hypotheses of Lemma `thintiming` on the divisors, as used in the proof
(only the lower bounds for `log D_i` and for `β_i` enter). -/
structure Hyp (D : Fin (n + 1) → ℝ → ℕ) (β : Fin (n + 1) → ℝ) (C₀ γ τ : ℝ) : Prop where
  pos : ∀ i s, 1 ≤ s → 0 < D i s
  nest : ∀ i s s', 1 ≤ s → s ≤ s' → D i s ∣ D i s'
  low : ∀ i s, 1 ≤ s → β i * s - C₀ ≤ Real.log (D i s)
  last : τ ≤ β (Fin.last n)
  other : ∀ i, i ≠ Fin.last n → 1 - γ ≤ β i
  γ0 : 0 ≤ γ
  γ1 : γ ≤ 1
  τ0 : 0 ≤ τ

variable {D : Fin (n + 1) → ℝ → ℕ} {β : Fin (n + 1) → ℝ} {C₀ γ τ : ℝ}

theorem bounds {a L : ℝ} {κ : Type} {t : κ → ℤ}
    (ht : ∀ k, t k ∈ times a L) (k : κ) : a ≤ t k ∧ (t k : ℝ) ≤ a + L :=
  mem_times.mp (ht k)

theorem sum_ne_zero {x : ℤ → Fin (n + 1) → ℤ} {t : ℤ} (bad : Nested.BadRow D γ t (x t)) :
    ∑ i, X x t i ≠ 0 := by
  have h := bad.2.2.1
  intro z
  have z' : ((∑ i, x t i : ℤ) : ℚ) = 0 := by
    push_cast
    exact z
  have z'' : (∑ i, x t i : ℤ) = 0 := by exact_mod_cast z'
  rw [z'', Int.cast_zero, abs_zero] at h
  exact lt_irrefl 0 h

/-- **Case `e_m ∈ V`** (and the root): the rows of one interval `[b, b + L]`
whose span contains the last coordinate vector. -/
theorem last_bound (H : Hyp D β C₀ γ τ) (x : ℤ → Fin (n + 1) → ℤ) {b L : ℝ} (hb : 1 ≤ b)
    (bad : ∀ t ∈ times b L, Nested.BadRow D γ t (x t))
    (hl : Pi.single (Fin.last n) 1 ∈ span x b L) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ ≤ n + 1 ∧
      (τ + ((ρ : ℝ) - 1) * (1 - γ)) * b - ρ * C₀ ≤
        Real.log ρ.factorial + ((ρ : ℝ) - 1 + ρ * γ) * (b + L) := by
  classical
  obtain ⟨κ, _, _, t, ht, li, sp, card⟩ := exists_basis x b L
  set y : κ → Fin (n + 1) → ℚ := fun k => X x (t k) with hy
  have hl' : Pi.single (Fin.last n) 1 ∈ Submodule.span ℚ (Set.range y) := by rw [sp]; exact hl
  let U : Set (Fin (n + 1)) := Set.univ
  have liJ : LinearIndependent ℚ (fun k => fun j : U => y k j) := by
    refine li.map' (LinearMap.funLeft ℚ ℚ (Subtype.val : U → Fin (n + 1)))
      (LinearMap.ker_eq_bot'.mpr fun v hv => funext fun j => ?_)
    have := congrFun hv ⟨j, Set.mem_univ j⟩
    simpa [LinearMap.funLeft_apply] using this
  obtain ⟨e, ei, -, hdet⟩ := exists_cols y U liJ
  obtain ⟨l₀, el₀, c1⟩ := coeff_last y e ei hdet hl'
  have up := upper D H.nest x t e (coeffs y e) hdet (minor_coeffs y e hdet) H.γ0 hb
    (bounds ht) (fun k => bad _ (ht k)) l₀
  rw [c1, Rat.cast_one, abs_one, mul_one] at up
  set ρ := Fintype.card κ with hρ
  have ρ1 : 1 ≤ ρ := Fintype.card_pos_iff.mpr ⟨l₀⟩
  refine ⟨ρ, ρ1, by rw [card]; exact finrank_le x b L, ?_⟩
  set B := b + L
  have cast1 : (((ρ - 1 : ℕ) : ℕ) : ℝ) = (ρ : ℝ) - 1 := by
    rw [Nat.cast_sub ρ1, Nat.cast_one]
  rw [← Real.exp_nat_mul, ← Real.exp_add] at up
  have fpos : (0 : ℝ) < ρ.factorial := by exact_mod_cast Nat.factorial_pos ρ
  have c0 : (1 : ℝ) ≤ ((⌈b⌉ : ℤ) : ℝ) := hb.trans (Int.le_ceil b)
  have Ppos : (0 : ℝ) < ∏ l, ((D (e l) (⌈b⌉ : ℝ) : ℕ) : ℝ) :=
    Finset.prod_pos fun l _ => by exact_mod_cast H.pos (e l) _ c0
  have lb := log_bound Ppos fpos up
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀),
    Real.log_mul (by exact_mod_cast (H.pos (e l₀) _ c0).ne')
      (Finset.prod_pos fun l _ => by exact_mod_cast H.pos (e l) _ c0).ne'] at lb
  have first : τ * b - C₀ ≤ Real.log ((D (e l₀) (⌈b⌉ : ℝ) : ℕ) : ℝ) := by
    have h1 := H.low (e l₀) _ c0
    rw [el₀] at h1 ⊢
    have h2 : τ * b ≤ β (Fin.last n) * ((⌈b⌉ : ℤ) : ℝ) :=
      (mul_le_mul_of_nonneg_left (Int.le_ceil b) H.τ0).trans
        (mul_le_mul_of_nonneg_right H.last (by linarith))
    linarith
  have rest := log_prod_ge D H.pos H.low e (univ.erase l₀) (q := 1 - γ) (by linarith [H.γ1]) hb
    (fun l hl => H.other (e l) fun h => (Finset.mem_erase.mp hl).1 (ei (h.trans el₀.symm)))
  rw [Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ, ← hρ] at rest
  rw [Nat.cast_sub ρ1, Nat.cast_one] at rest
  rw [cast1] at lb
  have e1 : γ * B + ((ρ : ℝ) - 1) * ((1 + γ) * B) = ((ρ : ℝ) - 1 + ρ * γ) * B := by ring
  nlinarith

/-- **Case `e_m ∉ V`**: two intervals `[a, a + L]` and `[b, b + L]` with the
same span `V`. -/
theorem two_bound (H : Hyp D β C₀ γ τ) (x : ℤ → Fin (n + 1) → ℤ) {a b L : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) (badL : ∀ t ∈ times a L, Nested.BadRow D γ t (x t))
    (badR : ∀ t ∈ times b L, Nested.BadRow D γ t (x t)) (eq : span x a L = span x b L)
    (hl : Pi.single (Fin.last n) 1 ∉ span x a L) (one : 1 ≤ finrank ℚ (span x a L)) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ ≤ n + 1 ∧
      ((ρ : ℝ) - 1) * ((1 - γ) * a - C₀) + ρ * ((1 - γ) * b - C₀) ≤
        2 * Real.log ρ.factorial + ρ * ((1 + γ) * (a + L)) + ((ρ : ℝ) - 1 + ρ * γ) * (b + L) := by
  classical
  have hb : 1 ≤ b := ha.trans hab
  obtain ⟨κ, _, _, tL, htL, liL, spL, cardL⟩ := exists_basis x a L
  obtain ⟨κR, _, _, tR, htR, liR, spR, cardR⟩ := exists_basis x b L
  let σ : κR ≃ κ := Fintype.equivOfCardEq (by rw [cardR, cardL, eq])
  set yL : κ → Fin (n + 1) → ℚ := fun k => X x (tL k) with hyL
  set z : κ → Fin (n + 1) → ℚ := fun k => X x (tR (σ.symm k)) with hz
  let J : Set (Fin (n + 1)) := {j | j ≠ Fin.last n}
  have liJ : LinearIndependent ℚ (fun k => fun j : J => yL k j) := by
    refine liL.map (f := LinearMap.funLeft ℚ ℚ (Subtype.val : J → Fin (n + 1))) ?_
    rw [Submodule.disjoint_def]
    intro v hv hk
    rw [LinearMap.mem_ker] at hk
    have vj : ∀ j, j ≠ Fin.last n → v j = 0 := fun j hj => by
      have := congrFun hk ⟨j, hj⟩
      simpa [LinearMap.funLeft_apply] using this
    set c0 := v (Fin.last n) with hc0
    have hv' : v = c0 • Pi.single (Fin.last n) 1 := by
      funext j
      by_cases hj : j = Fin.last n
      · subst hj
        simp [hc0]
      · simp [Pi.single_eq_of_ne hj, vj j hj]
    by_cases c : c0 = 0
    · rw [hv', c, zero_smul]
    · exfalso
      apply hl
      rw [← spL]
      have : Pi.single (Fin.last n) (1 : ℚ) = c0⁻¹ • v := by
        rw [hv', smul_smul, inv_mul_cancel₀ c, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hv
  obtain ⟨e, ei, eJ, hdet⟩ := exists_cols yL J liJ
  set c := coeffs yL e with hc
  have k0 : Nonempty κ := Fintype.card_pos_iff.mp (by rw [cardL]; exact one)
  obtain ⟨k0⟩ := k0
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, c l₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have r := rep yL e hdet (Submodule.subset_span (Set.mem_range_self k0))
    rw [← hc] at r
    simp only [hall, zero_mul, Finset.sum_const_zero] at r
    exact sum_ne_zero (badL _ (htL k0)) r
  have liz : LinearIndependent ℚ z := liR.comp σ.symm σ.symm.injective
  have subz : ∀ k, z k ∈ Submodule.span ℚ (Set.range yL) := fun k => by
    rw [spL, eq, ← spR]
    exact Submodule.subset_span ⟨σ.symm k, rfl⟩
  obtain ⟨hdetz, hsysz⟩ := transfer yL z e hdet liz subz
  have lo := lower D H.nest x tL e c hdet (minor_coeffs yL e hdet) H.γ0 ha (bounds htL)
    (fun k => badL _ (htL k)) l₀ hl₀
  have up := upper D H.nest x (fun k => tR (σ.symm k)) e c hdetz hsysz H.γ0 hb
    (fun k => bounds htR (σ.symm k)) (fun k => badR _ (htR (σ.symm k))) l₀
  set ρ := Fintype.card κ with hρ
  have ρ1 : 1 ≤ ρ := by
    have h1 := one
    rw [← cardL] at h1
    exact h1
  refine ⟨ρ, ρ1, by have h2 := finrank_le x a L; rw [← cardL] at h2; exact h2, ?_⟩
  have Λpos : (0 : ℝ) < |(c l₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast hl₀)
  have fpos : (0 : ℝ) < ρ.factorial := by exact_mod_cast Nat.factorial_pos ρ
  have ca : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := ha.trans (Int.le_ceil a)
  have cb : (1 : ℝ) ≤ ((⌈b⌉ : ℤ) : ℝ) := hb.trans (Int.le_ceil b)
  have PL : (0 : ℝ) < ∏ l ∈ univ.erase l₀, ((D (e l) (⌈a⌉ : ℝ) : ℕ) : ℝ) :=
    Finset.prod_pos fun l _ => by exact_mod_cast H.pos (e l) _ ca
  have PR : (0 : ℝ) < ∏ l, ((D (e l) (⌈b⌉ : ℝ) : ℕ) : ℝ) :=
    Finset.prod_pos fun l _ => by exact_mod_cast H.pos (e l) _ cb
  -- logarithms of the lower bound
  rw [← Real.exp_nat_mul, mul_comm ((ρ.factorial : ℕ) : ℝ) _, mul_assoc,
    mul_comm (Real.exp _) _, ← mul_assoc] at lo
  have llo := log_bound PL (mul_pos fpos Λpos) (by simpa only [mul_comm] using lo)
  rw [Real.log_mul fpos.ne' Λpos.ne'] at llo
  -- logarithms of the upper bound
  rw [← Real.exp_nat_mul, ← Real.exp_add] at up
  have lup := log_bound (mul_pos PR Λpos) fpos up
  rw [Real.log_mul PR.ne' Λpos.ne'] at lup
  -- the divisors
  have qa := log_prod_ge D H.pos H.low e (univ.erase l₀) (q := 1 - γ) (by linarith [H.γ1]) ha
    (fun l _ => H.other (e l) (eJ l))
  have qb := log_prod_ge D H.pos H.low e univ (q := 1 - γ) (by linarith [H.γ1]) hb
    (fun l _ => H.other (e l) (eJ l))
  rw [Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ, ← hρ,
    Nat.cast_sub ρ1, Nat.cast_one] at qa
  rw [Finset.card_univ, ← hρ] at qb
  have cast1 : (((ρ - 1 : ℕ) : ℕ) : ℝ) = (ρ : ℝ) - 1 := by
    rw [Nat.cast_sub ρ1, Nat.cast_one]
  rw [cast1] at lup
  have e1 : γ * (b + L) + ((ρ : ℝ) - 1) * ((1 + γ) * (b + L)) =
      ((ρ : ℝ) - 1 + ρ * γ) * (b + L) := by ring
  linarith

/-! ### The tree of intervals -/

theorem bad_on {x : ℤ → Fin (n + 1) → ℤ} {T ℓ : ℝ}
    (bad : ∀ t : ℤ, T ≤ t → (t : ℝ) ≤ (1 + ℓ) * T → Nested.BadRow D γ t (x t))
    {a L : ℝ} (ha : T ≤ a) (hL : a + L ≤ (1 + ℓ) * T) :
    ∀ t ∈ times a L, Nested.BadRow D γ t (x t) := fun t ht => by
  obtain ⟨h1, h2⟩ := mem_times.mp ht
  exact bad t (ha.trans h1) (h2.trans hL)

/-- **The rank count along the tree of intervals.** If every integer time of
`[T, (1+ℓ)T]` has a bad row, the two cases give a contradiction once their
numerical conditions `E` (one interval whose span contains `e_m`) and `N` (two
children with the same span) are excluded. -/
theorem tree (H : Hyp D β C₀ γ τ) (x : ℤ → Fin (n + 1) → ℤ) {T ℓ ϑ : ℝ} (hT : 1 ≤ T)
    (hℓ0 : 0 ≤ ℓ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (leaf : 1 ≤ ℓ * ϑ ^ n * T)
    (bad : ∀ t : ℤ, T ≤ t → (t : ℝ) ≤ (1 + ℓ) * T → Nested.BadRow D γ t (x t))
    (E : ∀ ρ : ℕ, 1 ≤ ρ → ρ ≤ n + 1 → ∀ b L : ℝ, T ≤ b → 0 ≤ L → L ≤ ℓ * T →
      (τ + ((ρ : ℝ) - 1) * (1 - γ)) * b - ρ * C₀ ≤
        Real.log ρ.factorial + ((ρ : ℝ) - 1 + ρ * γ) * (b + L) → False)
    (N : ∀ ρ : ℕ, 1 ≤ ρ → ρ ≤ n + 1 → ∀ a z : ℝ, T ≤ a → 0 ≤ z → a + z * T ≤ (1 + ℓ) * T →
      ℓ * ϑ ^ (n - 1) ≤ z →
      ((ρ : ℝ) - 1) * ((1 - γ) * a - C₀) + ρ * ((1 - γ) * (a + (z - ϑ * z) * T) - C₀) ≤
        2 * Real.log ρ.factorial + ρ * ((1 + γ) * (a + ϑ * z * T)) +
          ((ρ : ℝ) - 1 + ρ * γ) * (a + (z - ϑ * z) * T + ϑ * z * T) → False) :
    False := by
  have T0 : 0 ≤ T := by linarith
  have rank : ∀ j, j ≤ n → ∀ a, T ≤ a → a + ℓ * ϑ ^ (n - j) * T ≤ (1 + ℓ) * T →
      j + 1 ≤ finrank ℚ (span x a (ℓ * ϑ ^ (n - j) * T)) := by
    intro j
    induction j with
    | zero =>
      intro _ a ha hL
      rw [Nat.sub_zero] at hL ⊢
      have ht : ⌈a⌉ ∈ times a (ℓ * ϑ ^ n * T) := by
        rw [mem_times]
        exact ⟨Int.le_ceil a, by linarith [Int.ceil_lt_add_one a]⟩
      have hb := bad_on bad ha hL _ ht
      have mem : X x ⌈a⌉ ∈ span x a (ℓ * ϑ ^ n * T) :=
        Submodule.subset_span ⟨⌈a⌉, Finset.mem_coe.mpr ht, rfl⟩
      have ne : X x ⌈a⌉ ≠ 0 := by
        intro z
        exact sum_ne_zero hb (by rw [z]; simp)
      apply Nat.one_le_iff_ne_zero.mpr
      intro z
      rw [Submodule.finrank_eq_zero] at z
      exact ne (by rw [z] at mem; exact (Submodule.mem_bot ℚ).mp mem)
    | succ j ih =>
      intro hj a ha hP
      set k := n - (j + 1) with hk
      have hk1 : n - j = k + 1 := by omega
      set z := ℓ * ϑ ^ k with hz
      set w := ℓ * ϑ ^ (n - j) with hw
      have wz : w = ϑ * z := by rw [hw, hk1, pow_succ, hz]; ring
      have z0 : 0 ≤ z := mul_nonneg hℓ0 (pow_nonneg hϑ0 _)
      have w0 : 0 ≤ w := by rw [wz]; exact mul_nonneg hϑ0 z0
      have wlez : w ≤ z := by rw [wz]; nlinarith
      set b := a + (z - w) * T with hb
      have hab : a ≤ b := by
        have : 0 ≤ (z - w) * T := mul_nonneg (by linarith) T0
        linarith
      have hL : a + w * T ≤ (1 + ℓ) * T := by nlinarith
      have hR : b + w * T ≤ (1 + ℓ) * T := by rw [hb]; nlinarith
      have rL := ih (by omega) a ha hL
      have rR := ih (by omega) b (ha.trans hab) hR
      by_contra hlt
      push Not at hlt
      have sL : span x a (w * T) ≤ span x a (z * T) :=
        span_mono x le_rfl (by nlinarith)
      have sR : span x b (w * T) ≤ span x a (z * T) :=
        span_mono x hab (by rw [hb]; nlinarith)
      have eL : span x a (w * T) = span x a (z * T) :=
        Submodule.eq_of_le_of_finrank_le sL (by omega)
      have eR : span x b (w * T) = span x a (z * T) :=
        Submodule.eq_of_le_of_finrank_le sR (by omega)
      by_cases hl : Pi.single (Fin.last n) 1 ∈ span x a (z * T)
      · rw [← eR] at hl
        obtain ⟨ρ, ρ1, ρn, ineq⟩ := last_bound H x (hT.trans (ha.trans hab))
          (bad_on bad (ha.trans hab) hR) hl
        refine E ρ ρ1 ρn b (w * T) (ha.trans hab) (mul_nonneg w0 T0) ?_ ineq
        have : w ≤ ℓ := by
          rw [hw]
          exact mul_le_of_le_one_right hℓ0 (pow_le_one₀ hϑ0 hϑ1)
        exact mul_le_mul_of_nonneg_right this T0
      · rw [← eL] at hl
        obtain ⟨ρ, ρ1, ρn, ineq⟩ := two_bound H x (hT.trans ha) hab (bad_on bad ha hL)
          (bad_on bad (ha.trans hab) hR) (eL.trans eR.symm) hl (by omega)
        refine N ρ ρ1 ρn a z ha z0 (by rw [hz] at hP ⊢; exact hP) ?_ ?_
        · rw [hz]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hϑ0 hϑ1 (by omega)) hℓ0
        · rw [hb, wz] at ineq
          exact ineq
  have root := rank n le_rfl T le_rfl (by rw [Nat.sub_self, pow_zero, mul_one]; ring_nf; linarith)
  rw [Nat.sub_self, pow_zero, mul_one] at root
  have top : span x T (ℓ * T) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact le_antisymm (finrank_le x T (ℓ * T)) root
  have hl : Pi.single (Fin.last n) 1 ∈ span x T (ℓ * T) := by rw [top]; exact Submodule.mem_top
  obtain ⟨ρ, ρ1, ρn, ineq⟩ := last_bound H x hT (bad_on bad le_rfl (by ring_nf; linarith)) hl
  exact E ρ ρ1 ρn T (ℓ * T) le_rfl (mul_nonneg hℓ0 T0) le_rfl ineq

end Spans

/-! ### The numerical conditions -/

section Arith

/-- Case `e_m ∈ V`: the inequality of `last_bound` forces `(τ/2) b ≤ log m! + m C₀`. -/
theorem e_arith {r M γ τ ℓ b L lf lM C : ℝ} (hr1 : 1 ≤ r) (hrM : r ≤ M) (hγ0 : 0 ≤ γ)
    (hℓ0 : 0 ≤ ℓ) (hb : 0 ≤ b) (hL : L ≤ ℓ * b) (hcond : (2 * M - 1) * γ + M * (1 + γ) * ℓ ≤ τ / 2)
    (hlf : lf ≤ lM) (hC : 0 ≤ C)
    (ineq : (τ + (r - 1) * (1 - γ)) * b - r * C ≤ lf + (r - 1 + r * γ) * (b + L)) :
    τ / 2 * b ≤ lM + M * C := by
  have A : (r - 1 + r * γ) * L ≤ (r - 1 + r * γ) * (ℓ * b) :=
    mul_le_mul_of_nonneg_left hL (by nlinarith)
  have B : (τ - (2 * r - 1) * γ - (r - 1 + r * γ) * ℓ) * b ≤ lf + r * C := by nlinarith
  have h1 : (2 * r - 1) * γ ≤ (2 * M - 1) * γ := mul_le_mul_of_nonneg_right (by linarith) hγ0
  have h2 : (r - 1 + r * γ) * ℓ ≤ M * (1 + γ) * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hℓ0
  have coef : τ / 2 ≤ τ - (2 * r - 1) * γ - (r - 1 + r * γ) * ℓ := by linarith
  have C' : r * C ≤ M * C := mul_le_mul_of_nonneg_right hrM hC
  calc τ / 2 * b ≤ (τ - (2 * r - 1) * γ - (r - 1 + r * γ) * ℓ) * b :=
        mul_le_mul_of_nonneg_right coef hb
    _ ≤ lf + r * C := B
    _ ≤ lM + M * C := by linarith

/-- Case `e_m ∉ V`: the inequality of `two_bound` for the two children of
`[a, a + zT]` forces `20 m γ T ≤ 2 log m! + 2 m C₀` when `z ≥ 64 m γ`. -/
theorem n_arith {r M γ a T z ϑ lf lM C : ℝ} (hr1 : 1 ≤ r) (hrM : r ≤ M) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hT : 0 ≤ T) (ha0 : 0 ≤ a) (hz0 : 0 ≤ z) (hb2 : a + z * T ≤ 2 * T)
    (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 1 / 16) (hϑM : 2 * M * ϑ ≤ 1 / 4) (hzγ : 64 * M * γ ≤ z)
    (hC : 0 ≤ C) (hlf : lf ≤ lM)
    (ineq : (r - 1) * ((1 - γ) * a - C) + r * ((1 - γ) * (a + (z - ϑ * z) * T) - C) ≤
      2 * lf + r * ((1 + γ) * (a + ϑ * z * T)) +
        (r - 1 + r * γ) * (a + (z - ϑ * z) * T + ϑ * z * T)) :
    20 * M * γ * T ≤ 2 * lM + 2 * M * C := by
  set b := a + (z - ϑ * z) * T with hb
  set w := ϑ * z with hw
  have s1 : (b - a) ≤ 2 * r * γ * b + (2 * r * γ - γ) * a + (2 * r - 1 + 2 * r * γ) * (w * T) +
      2 * lf + (2 * r - 1) * C := by nlinarith
  have zT : 0 ≤ z * T := mul_nonneg hz0 hT
  have wz : w ≤ z := by rw [hw]; nlinarith
  have b0 : 0 ≤ b := by rw [hb]; nlinarith
  have bT : b ≤ 2 * T := by rw [hb]; nlinarith
  have aT : a ≤ 2 * T := by nlinarith
  have rγ : r * γ ≤ M * γ := mul_le_mul_of_nonneg_right hrM hγ0
  have s2 : 2 * r * γ * b + (2 * r * γ - γ) * a ≤ 8 * M * γ * T := by
    have e1 : 2 * r * γ * b ≤ 2 * (M * γ) * (2 * T) := by
      have := mul_le_mul rγ bT b0 (by nlinarith)
      nlinarith
    have e2 : (2 * r * γ - γ) * a ≤ 2 * (M * γ) * (2 * T) := by
      have := mul_le_mul rγ aT ha0 (by nlinarith)
      nlinarith
    nlinarith
  have s3 : (2 * r - 1 + 2 * r * γ) * (w * T) ≤ (1 + γ) / 4 * (z * T) := by
    have c1 : (2 * r - 1 + 2 * r * γ) * ϑ ≤ (1 + γ) / 4 := by
      have : (2 * r - 1 + 2 * r * γ) ≤ 2 * M * (1 + γ) := by nlinarith
      calc (2 * r - 1 + 2 * r * γ) * ϑ ≤ 2 * M * (1 + γ) * ϑ :=
            mul_le_mul_of_nonneg_right this hϑ0
        _ = (2 * M * ϑ) * (1 + γ) := by ring
        _ ≤ 1 / 4 * (1 + γ) := mul_le_mul_of_nonneg_right hϑM (by linarith)
        _ = (1 + γ) / 4 := by ring
    calc (2 * r - 1 + 2 * r * γ) * (w * T) = ((2 * r - 1 + 2 * r * γ) * ϑ) * (z * T) := by
          rw [hw]; ring
      _ ≤ (1 + γ) / 4 * (z * T) := mul_le_mul_of_nonneg_right c1 zT
  have s4 : 2 * lf + (2 * r - 1) * C ≤ 2 * lM + 2 * M * C := by nlinarith
  have bw : b - a = z * T - w * T := by rw [hb, hw]; ring
  have wT : w * T ≤ z * T / 16 := by
    rw [hw]
    have := mul_le_mul_of_nonneg_right hϑ zT
    nlinarith
  have key : 7 / 16 * (z * T) ≤ 8 * M * γ * T + 2 * lM + 2 * M * C := by nlinarith
  have zγ : 64 * M * γ * T ≤ z * T := mul_le_mul_of_nonneg_right hzγ hT
  nlinarith

end Arith

/-! ### Lemma `thintiming`(i) for `m ≥ 2`, with the printed constants -/

/-- `ℓ₀ = min(ω/2, τ/(8m), 1/4)`. -/
noncomputable def ell (m : ℕ) (τ ω : ℝ) : ℝ := min (ω / 2) (min (τ / (8 * m)) (1 / 4))

/-- `ϑ = 1/(8m)`. -/
noncomputable def theta (m : ℕ) : ℝ := 1 / (8 * m)

/-- `γ = ℓ₀ ϑ^{m-2} / (64 m)`. -/
noncomputable def gam (m : ℕ) (τ ω : ℝ) : ℝ := ell m τ ω * theta m ^ (m - 2) / (64 * m)

/-- An explicit threshold `T₀(m, τ, ω, C₀)`. -/
noncomputable def threshold (m : ℕ) (τ ω C₀ : ℝ) : ℝ :=
  max (max 1 (1 / (ell m τ ω * theta m ^ (m - 1))))
    (max (2 * (Real.log m.factorial + m * C₀) / τ + 1)
      ((Real.log m.factorial + m * C₀) / (m * gam m τ ω) + 1))

/-- **Lemma `thintiming`(i) for `m = n + 1 ≥ 2`**, with the printed constants
`ℓ₀ = min(ω/2, τ/(8m), 1/4)`, `ϑ = 1/(8m)`, `γ = ℓ₀ ϑ^{m-2}/(64m)`: for every
`T ≥ T₀(m, τ, ω, C₀)` (explicit, `threshold`) some integer `t ∈ [T, (1+ω)T]`
admits no bad row with parameter `γ`. The divisors `D_i(t)` (real `t ≥ 1`) are
positive and nested, `|log D_i(t) - β_i t| ≤ C₀`, `1 - γ ≤ β_i` for `i < m` and
`τ ≤ β_m`; the upper bounds `β_i ≤ 1` of the printed statement are not used. -/
theorem timing (n : ℕ) (hn : 1 ≤ n) {τ ω C₀ : ℝ} (hτ0 : 0 < τ) (hω0 : 0 < ω)
    (D : Fin (n + 1) → ℝ → ℕ) (β : Fin (n + 1) → ℝ)
    (pos : ∀ i t, 1 ≤ t → 0 < D i t)
    (nest : ∀ i t t', 1 ≤ t → t ≤ t' → D i t ∣ D i t')
    (hlog : ∀ i t, 1 ≤ t → |Real.log (D i t) - β i * t| ≤ C₀)
    (hβ : ∀ i, i ≠ Fin.last n → 1 - gam (n + 1) τ ω ≤ β i)
    (hβm : τ ≤ β (Fin.last n))
    {T : ℝ} (hT : threshold (n + 1) τ ω C₀ ≤ T) :
    ∃ t : ℤ, T ≤ t ∧ (t : ℝ) ≤ (1 + ω) * T ∧ ∀ x, ¬ Nested.BadRow D (gam (n + 1) τ ω) t x := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((n + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ l : ℝ, l = ell (n + 1) τ ω := ⟨_, rfl⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ t : ℝ, t = theta (n + 1) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ g : ℝ, g = gam (n + 1) τ ω := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ X : ℝ, X = Real.log ((n + 1).factorial : ℝ) + M * C₀ := ⟨_, rfl⟩
  have hγ' : gam (n + 1) τ ω = ℓ * ϑ ^ (n - 1) / (64 * M) := by
    rw [gam, ← hℓ, ← hϑ, ← hM, show n + 1 - 2 = n - 1 by omega]
  unfold threshold at hT
  rw [← hℓ, ← hϑ, ← hM, show n + 1 - 1 = n by omega, ← hγ, ← hX₀] at hT
  rw [← hγ] at hβ ⊢
  have hM2 : (2 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 2 ≤ n + 1)
  have ℓpos : 0 < ℓ := by
    rw [hℓ, ell]
    exact lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  have ℓτ : ℓ ≤ τ / (8 * M) := by
    rw [hℓ, ell, hM]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have ℓq : ℓ ≤ 1 / 4 := by
    rw [hℓ, ell]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have ℓω : ℓ ≤ ω / 2 := by
    rw [hℓ, ell]
    exact min_le_left _ _
  have ϑM : 8 * M * ϑ = 1 := by
    rw [hϑ, theta, ← hM]
    field_simp
  have ϑpos : 0 < ϑ := by nlinarith
  have ϑ16 : ϑ ≤ 1 / 16 := by nlinarith
  have ϑ1 : ϑ ≤ 1 := by linarith
  have pn1 : ϑ ^ (n - 1) ≤ 1 := pow_le_one₀ ϑpos.le ϑ1
  have pn0 : 0 < ϑ ^ (n - 1) := pow_pos ϑpos _
  have γdef : 64 * M * γ = ℓ * ϑ ^ (n - 1) := by
    rw [hγ, hγ']
    field_simp
  have γpos : 0 < γ := by
    have : 0 < 64 * M * γ := by rw [γdef]; positivity
    nlinarith
  have Mγ : M * γ ≤ ℓ / 64 := by nlinarith
  have γ1 : γ ≤ 1 := by nlinarith
  have Mℓ : M * ℓ ≤ τ / 8 := by
    have h8 := mul_le_mul_of_nonneg_left ℓτ (by linarith : (0 : ℝ) ≤ M)
    have e8 : M * (τ / (8 * M)) = τ / 8 := by field_simp
    linarith
  have cond : (2 * M - 1) * γ + M * (1 + γ) * ℓ ≤ τ / 2 := by nlinarith
  have hT1 : 1 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTleaf : 1 / (ℓ * ϑ ^ n) ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have leaf : 1 ≤ ℓ * ϑ ^ n * T := by
    have p : 0 < ℓ * ϑ ^ n := by positivity
    rw [div_le_iff₀ p] at hTleaf
    linarith
  have C0 : 0 ≤ C₀ := (abs_nonneg _).trans (hlog (Fin.last n) 1 le_rfl)
  have lf0 : 0 ≤ Real.log ((n + 1).factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have X0 : 0 ≤ X₀ := by rw [hX₀]; nlinarith
  have hTE : 2 * X₀ / τ + 1 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTN : X₀ / (M * γ) + 1 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have T0 : 0 ≤ T := by linarith
  have rootω : (1 + ℓ) * T ≤ (1 + ω) * T := mul_le_mul_of_nonneg_right (by linarith) T0
  have lfle : ∀ ρ : ℕ, ρ ≤ n + 1 →
      Real.log (ρ.factorial : ℝ) ≤ Real.log ((n + 1).factorial : ℝ) := fun ρ h =>
    Real.log_le_log (by exact_mod_cast Nat.factorial_pos ρ)
      (by exact_mod_cast Nat.factorial_le h)
  by_contra hne
  push Not at hne
  have ex : ∀ t : ℤ, ∃ y : Fin (n + 1) → ℤ,
      T ≤ t → (t : ℝ) ≤ (1 + ℓ) * T → Nested.BadRow D γ t y := fun t => by
    by_cases h : T ≤ t ∧ (t : ℝ) ≤ (1 + ℓ) * T
    · obtain ⟨y, hy⟩ := hne t h.1 (h.2.trans rootω)
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose x hx using ex
  have H : Hyp D β C₀ γ τ :=
    { pos := pos
      nest := nest
      low := fun i s hs => by
        have := abs_le.mp (hlog i s hs)
        linarith
      last := hβm
      other := hβ
      γ0 := γpos.le
      γ1 := γ1
      τ0 := hτ0.le }
  refine tree H x hT1 ℓpos.le ϑpos.le ϑ1 leaf hx ?_ ?_
  · intro ρ ρ1 ρn b L hb hL0 hL ineq
    have hrM : (ρ : ℝ) ≤ M := by rw [hM]; exact_mod_cast ρn
    have hL' : L ≤ ℓ * b := hL.trans (mul_le_mul_of_nonneg_left hb ℓpos.le)
    have key := e_arith (r := ρ) (M := M) (by exact_mod_cast ρ1) hrM γpos.le ℓpos.le
      (by linarith) hL' cond (lfle ρ ρn) C0 ineq
    rw [← hX₀] at key
    have h1 : τ / 2 * (2 * X₀ / τ + 1) ≤ τ / 2 * b :=
      mul_le_mul_of_nonneg_left (hTE.trans hb) (by linarith)
    have h2 : τ / 2 * (2 * X₀ / τ + 1) = X₀ + τ / 2 := by field_simp
    linarith
  · intro ρ ρ1 ρn a z ha hz0 hP hz ineq
    have hrM : (ρ : ℝ) ≤ M := by rw [hM]; exact_mod_cast ρn
    have hb2 : a + z * T ≤ 2 * T := by nlinarith
    have key := n_arith (r := ρ) (M := M) (by exact_mod_cast ρ1) hrM γpos.le γ1 T0
      (by linarith) hz0 hb2 ϑpos.le ϑ16 (by linarith) (by rw [γdef]; exact hz) C0
      (lfle ρ ρn) ineq
    have Mγpos : 0 < M * γ := by positivity
    have hTN' : X₀ + M * γ ≤ M * γ * T := by
      have h1 := mul_le_mul_of_nonneg_left hTN Mγpos.le
      have h2 : M * γ * (X₀ / (M * γ) + 1) = X₀ + M * γ := by field_simp
      linarith
    have Mγpos' := Mγpos
    linarith

end CandidateI.Scales
