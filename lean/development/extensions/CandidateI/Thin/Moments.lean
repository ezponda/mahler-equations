import ArticleOne.I4ContactoAngleFejer

/-!
# Random phase sums over a finite probability space (proof of Lemma `thinpack`)

Article I-R9, Section `thinpacksec`. The printed proof takes independent uniform
`t_1, ..., t_N ∈ ℝ/ℤ` and the sums `Z_j = Σ_i e(t_i + j φ_i)`; it uses
`E|Z_j|² = N`, `E|Z_j|⁴ = 2N² − N` and the Paley–Zygmund inequality to find `t`
for which at least `9H/32` integers `j ∈ [0, H]` have `|Z_j| ≥ √N/2`.

Here the torus is replaced by the finite probability space `Fin N → Fin 3`
(each `t_i` uniform among `0, 1/3, 2/3`). The moments used are the same:
`E e(Σ c_i t_i) = [3 ∣ c_i for all i]`, and the coefficient vector of
`t_a − t_b + t_c − t_d` has entries in `[−2, 2]`, so the fourth moment is bounded
as on the torus (`fourth`: `Σ_t |Z|⁴ ≤ 3^N · 2N²`). No integration is used.

Main results:
* `sum_char`: `Σ_t e((Σ_i c_i t_i)/3) = 3^N` if `3 ∣ c_i` for all `i`, else `0`;
* `second`, `fourth`: the second and fourth moments of `Σ_i w_i e(t_i/3)`;
* `paley`: the Paley–Zygmund inequality on a finite set, with the constant `9/32`;
* `many_large`: some `t` has `|Z_j(t)|² ≥ N/4` for at least `9(H+1)/32` integers
  `0 ≤ j ≤ H`.
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Real Finset I4Contacto.Angles

noncomputable section

theorem phaseExp_sum' {ι : Type} (s : Finset ι) (x : ι → ℝ) :
    phaseExp (∑ i ∈ s, x i) = ∏ i ∈ s, phaseExp (x i) := by
  unfold phaseExp
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]

theorem phaseExp_neg (x : ℝ) : phaseExp (-x) = (starRingEnd ℂ) (phaseExp x) :=
  (phaseExp_conj x).symm

/-- `Σ_{x<3} e(cx/3)` is `3` if `3 ∣ c` and `0` otherwise. -/
theorem sum_three (c : ℤ) :
    ∑ x : Fin 3, phaseExp ((c : ℝ) * ((x : ℕ) : ℝ) / 3) = if (3 : ℤ) ∣ c then 3 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => phaseExp ((c : ℝ) * (x : ℝ) / 3)) 3]
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, mul_zero, zero_div, phaseExp_zero,
    zero_add, Nat.cast_one, mul_one]
  set z := phaseExp ((c : ℝ) / 3) with hz
  have h2 : phaseExp ((c : ℝ) * ((2 : ℕ) : ℝ) / 3) = z ^ 2 := by
    rw [hz, ← phaseExp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h2]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : z = 1 := by
      rw [hz]
      push_cast
      rw [show (3 * (k : ℝ)) / 3 = ((k : ℤ) : ℝ) by ring]
      exact phaseExp_int k
    rw [this]
    norm_num
  · have z3 : z ^ 3 = 1 := by
      rw [hz, ← phaseExp_nat_mul, show ((3 : ℕ) : ℝ) * ((c : ℝ) / 3) = ((c : ℤ) : ℝ) by
        push_cast; ring]
      exact phaseExp_int c
    have z1 : z ≠ 1 := by
      intro e
      have g := phaseExp_gap ((c : ℝ) / 3)
      rw [← hz, e, sub_self, norm_zero] at g
      have h0 : circleDistance ((c : ℝ) / 3) = 0 :=
        le_antisymm (by linarith) (abs_nonneg _)
      unfold circleDistance at h0
      have e2 : (c : ℝ) / 3 - (round ((c : ℝ) / 3) : ℤ) = 0 := abs_eq_zero.mp h0
      apply h
      refine ⟨round ((c : ℝ) / 3), ?_⟩
      have : (c : ℝ) = 3 * ((round ((c : ℝ) / 3) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have key : (z - 1) * (1 + z + z ^ 2) = 0 := by
      have : (z - 1) * (1 + z + z ^ 2) = z ^ 3 - 1 := by ring
      rw [this, z3, sub_self]
    have := (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr z1)
    rw [← this]

/-- Orthogonality of the characters of `(ℤ/3)^N`. -/
theorem sum_char (N : ℕ) (c : Fin N → ℤ) :
    ∑ t : Fin N → Fin 3, phaseExp (∑ i, (c i : ℝ) * ((t i : ℕ) : ℝ) / 3) =
      if ∀ i, (3 : ℤ) ∣ c i then (3 : ℂ) ^ N else 0 := by
  simp_rw [phaseExp_sum']
  have h := Fintype.prod_sum (fun (i : Fin N) (y : Fin 3) => phaseExp ((c i : ℝ) * ((y : ℕ) : ℝ) / 3))
  calc _ = ∏ i, ∑ y : Fin 3, phaseExp ((c i : ℝ) * ((y : ℕ) : ℝ) / 3) := h.symm
    _ = _ := by
      simp_rw [sum_three]
      rw [Fintype.prod_ite_zero]
      simp

/-- The random sum `Σ_i w_i e(t_i/3)`. -/
def rsum {N : ℕ} (w : Fin N → ℂ) (t : Fin N → Fin 3) : ℂ :=
  ∑ i, w i * phaseExp (((t i : ℕ) : ℝ) / 3)

/-- The indicator coefficient of index `a`. -/
def ind {N : ℕ} (a : Fin N) (i : Fin N) : ℤ := if i = a then 1 else 0

theorem sum_ind {N : ℕ} (a : Fin N) (t : Fin N → Fin 3) :
    ∑ i, ((ind a i : ℤ) : ℝ) * ((t i : ℕ) : ℝ) / 3 = ((t a : ℕ) : ℝ) / 3 := by
  have e : ∀ i, ((ind a i : ℤ) : ℝ) * ((t i : ℕ) : ℝ) / 3 =
      if i = a then ((t a : ℕ) : ℝ) / 3 else 0 := by
    intro i
    unfold ind
    split_ifs with h
    · subst h
      simp
    · simp
  simp_rw [e]
  simp

theorem ind_self {N : ℕ} (a : Fin N) : ind a a = 1 := by simp [ind]

theorem ind_ne {N : ℕ} {a i : Fin N} (h : i ≠ a) : ind a i = 0 := by simp [ind, h]

theorem ind_nonneg {N : ℕ} (a i : Fin N) : 0 ≤ ind a i := by
  unfold ind; split <;> norm_num

theorem ind_le {N : ℕ} (a i : Fin N) : ind a i ≤ 1 := by
  unfold ind; split <;> norm_num

theorem term_pair {N : ℕ} (w : Fin N → ℂ) (t : Fin N → Fin 3) (a b : Fin N) :
    w a * phaseExp (((t a : ℕ) : ℝ) / 3) * (starRingEnd ℂ) (w b * phaseExp (((t b : ℕ) : ℝ) / 3)) =
      w a * (starRingEnd ℂ) (w b) *
        phaseExp (∑ i, (((ind a i - ind b i : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3) := by
  have hs : ∑ i, (((ind a i - ind b i : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3 =
      ((t a : ℕ) : ℝ) / 3 + -(((t b : ℕ) : ℝ) / 3) := by
    simp only [Int.cast_sub, sub_mul, sub_div, sum_sub_distrib, sum_ind]
    ring
  rw [hs, phaseExp_add, phaseExp_neg, map_mul]
  ring

theorem sq_expand {N : ℕ} (w : Fin N → ℂ) (t : Fin N → Fin 3) :
    rsum w t * (starRingEnd ℂ) (rsum w t) =
      ∑ a, ∑ b, w a * (starRingEnd ℂ) (w b) *
        phaseExp (∑ i, (((ind a i - ind b i : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3) := by
  unfold rsum
  rw [map_sum, sum_mul_sum]
  simp_rw [term_pair]

/-- **Second moment**, complex form. -/
theorem second_c {N : ℕ} (w : Fin N → ℂ) :
    ∑ t : Fin N → Fin 3, rsum w t * (starRingEnd ℂ) (rsum w t) =
      3 ^ N * ∑ a, w a * (starRingEnd ℂ) (w a) := by
  simp_rw [sq_expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  simp_rw [← mul_sum, sum_char]
  rw [sum_eq_single a]
  · have hc : (∀ i, (3 : ℤ) ∣ ind a i - ind a i) := fun i => by simp
    rw [ite_eq_left hc]
    ring
  · intro b _ hb
    have hn : ¬ (∀ i, (3 : ℤ) ∣ ind a i - ind b i) := by
      intro h
      have := h a
      rw [ind_self, ind_ne (fun e : a = b => hb e.symm)] at this
      omega
    rw [ite_eq_right hn]
    ring
  · intro h
    exact absurd (mem_univ a) h

/-- **Second moment.** `Σ_t |Σ_i w_i e(t_i/3)|² = 3^N Σ_i |w_i|²`. -/
theorem second {N : ℕ} (w : Fin N → ℂ) :
    ∑ t : Fin N → Fin 3, ‖rsum w t‖ ^ 2 = 3 ^ N * ∑ i, ‖w i‖ ^ 2 := by
  have h := second_c w
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

theorem cond_quad {N : ℕ} {a b c d : Fin N}
    (h : ∀ i, (3 : ℤ) ∣ ind a i - ind b i + (ind c i - ind d i)) :
    (b = a ∧ d = c) ∨ (d = a ∧ b = c) := by
  by_contra hne
  push Not at hne
  by_cases hab : b = a
  · have hdc := hne.1 hab
    have := h c
    rw [hab, ind_self, ind_ne (fun e : c = d => hdc e.symm)] at this
    omega
  · by_cases hda : d = a
    · have hbc := hne.2 hda
      have := h c
      rw [hda, ind_self, ind_ne (fun e : c = b => hbc e.symm)] at this
      omega
    · have := h a
      rw [ind_self, ind_ne (fun e : a = b => hab e.symm), ind_ne (fun e : a = d => hda e.symm)]
        at this
      have h0 := ind_nonneg c a
      have h1 := ind_le c a
      omega

theorem term_quad {N : ℕ} (w : Fin N → ℂ) (t : Fin N → Fin 3) (a b c d : Fin N) :
    w a * (starRingEnd ℂ) (w b) *
        phaseExp (∑ i, (((ind a i - ind b i : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3) *
      (w c * (starRingEnd ℂ) (w d) *
        phaseExp (∑ i, (((ind c i - ind d i : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3)) =
      (w a * (starRingEnd ℂ) (w b) * (w c * (starRingEnd ℂ) (w d))) *
        phaseExp (∑ i, (((ind a i - ind b i + (ind c i - ind d i) : ℤ)) : ℝ) *
          ((t i : ℕ) : ℝ) / 3) := by
  have hs : ∑ i, (((ind a i - ind b i + (ind c i - ind d i) : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3 =
      ∑ i, (((ind a i - ind b i : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3 +
        ∑ i, (((ind c i - ind d i : ℤ)) : ℝ) * ((t i : ℕ) : ℝ) / 3 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    push_cast
    ring
  rw [hs, phaseExp_add]
  ring

theorem fourth_expand {N : ℕ} (w : Fin N → ℂ) (t : Fin N → Fin 3) :
    ((‖rsum w t‖ ^ 4 : ℝ) : ℂ) = ∑ a, ∑ b, ∑ c, ∑ d,
      (w a * (starRingEnd ℂ) (w b) * (w c * (starRingEnd ℂ) (w d))) *
        phaseExp (∑ i, (((ind a i - ind b i + (ind c i - ind d i) : ℤ)) : ℝ) *
          ((t i : ℕ) : ℝ) / 3) := by
  have h4 : ((‖rsum w t‖ ^ 4 : ℝ) : ℂ) = (rsum w t * (starRingEnd ℂ) (rsum w t)) *
      (rsum w t * (starRingEnd ℂ) (rsum w t)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [h4, sq_expand, sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun c _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun d _ => ?_)
  exact term_quad w t a b c d

theorem count_one (N : ℕ) (x : ℝ) :
    ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      (if b = a ∧ d = c then x else 0) = N ^ 2 * x := by
  have e : ∀ a b c : Fin N, ∑ d : Fin N, (if b = a ∧ d = c then x else 0) =
      if b = a then x else 0 := by
    intro a b c
    by_cases h1 : b = a <;> simp [h1]
  simp_rw [e]
  simp [sum_ite_eq']
  ring

theorem count_two' (N : ℕ) (x : ℝ) :
    ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      (if d = a ∧ b = c then x else 0) = N ^ 2 * x := by
  have e : ∀ a b c : Fin N, ∑ d : Fin N, (if d = a ∧ b = c then x else 0) =
      if b = c then x else 0 := by
    intro a b c
    by_cases h1 : b = c <;> simp [h1]
  simp_rw [e]
  simp [sum_ite_eq]
  ring

theorem count_two (N : ℕ) (x : ℝ) :
    ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      ((if b = a ∧ d = c then x else 0) + (if d = a ∧ b = c then x else 0)) = 2 * N ^ 2 * x := by
  simp only [sum_add_distrib]
  rw [count_one, count_two']
  ring

/-- **Fourth moment.** For `|w_i| = 1`, `Σ_t |Σ_i w_i e(t_i/3)|⁴ ≤ 3^N · 2N²`. -/
theorem fourth {N : ℕ} (w : Fin N → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    ∑ t : Fin N → Fin 3, ‖rsum w t‖ ^ 4 ≤ 3 ^ N * (2 * N ^ 2) := by
  have hsum : ((∑ t : Fin N → Fin 3, ‖rsum w t‖ ^ 4 : ℝ) : ℂ) = ∑ a, ∑ b, ∑ c, ∑ d,
      (w a * (starRingEnd ℂ) (w b) * (w c * (starRingEnd ℂ) (w d))) *
        (if ∀ i, (3 : ℤ) ∣ ind a i - ind b i + (ind c i - ind d i) then (3 : ℂ) ^ N else 0) := by
    rw [Complex.ofReal_sum]
    simp_rw [fourth_expand]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun c _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun d _ => ?_)
    rw [← mul_sum, sum_char]
  have nn : 0 ≤ ∑ t : Fin N → Fin 3, ‖rsum w t‖ ^ 4 := sum_nonneg (fun t _ => by positivity)
  have hn : ∑ t : Fin N → Fin 3, ‖rsum w t‖ ^ 4 =
      ‖((∑ t : Fin N → Fin 3, ‖rsum w t‖ ^ 4 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg nn]
  rw [hn, hsum]
  have term : ∀ a b c d : Fin N,
      ‖(w a * (starRingEnd ℂ) (w b) * (w c * (starRingEnd ℂ) (w d))) *
        (if ∀ i, (3 : ℤ) ∣ ind a i - ind b i + (ind c i - ind d i) then (3 : ℂ) ^ N else 0)‖ ≤
      (if b = a ∧ d = c then (3 : ℝ) ^ N else 0) + (if d = a ∧ b = c then (3 : ℝ) ^ N else 0) := by
    intro a b c d
    rw [norm_mul]
    have h1 : ‖w a * (starRingEnd ℂ) (w b) * (w c * (starRingEnd ℂ) (w d))‖ = 1 := by
      simp only [norm_mul, Complex.norm_conj, hw, mul_one]
    rw [h1, one_mul]
    have p1 : (0 : ℝ) ≤ if b = a ∧ d = c then (3 : ℝ) ^ N else 0 := by split <;> positivity
    have p2 : (0 : ℝ) ≤ if d = a ∧ b = c then (3 : ℝ) ^ N else 0 := by split <;> positivity
    by_cases hc : ∀ i, (3 : ℤ) ∣ ind a i - ind b i + (ind c i - ind d i)
    · rw [ite_eq_left hc, norm_pow, Complex.norm_ofNat]
      rcases cond_quad hc with h | h
      · rw [ite_eq_left h]
        linarith
      · rw [ite_eq_left h]
        linarith
    · rw [ite_eq_right hc, norm_zero]
      linarith
  calc _ ≤ ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          ((if b = a ∧ d = c then (3 : ℝ) ^ N else 0) +
            (if d = a ∧ b = c then (3 : ℝ) ^ N else 0)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
        exact term a b c d
    _ = 3 ^ N * (2 * N ^ 2) := by
        rw [count_two]
        ring

/-- **Paley–Zygmund** on a finite set: if `V` has mean at least `μ > 0` and
mean square at most `2μ²`, then `V ≥ μ/4` on at least `9/32` of the points. -/
theorem paley {Ω : Type} [Fintype Ω] (V : Ω → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (m1 : (Fintype.card Ω : ℝ) * μ ≤ ∑ x, V x)
    (m2 : ∑ x, V x ^ 2 ≤ Fintype.card Ω * (2 * μ ^ 2)) :
    (9 / 32 : ℝ) * Fintype.card Ω ≤ ((univ.filter (fun x => μ / 4 ≤ V x)).card : ℝ) := by
  classical
  set S := univ.filter (fun x => μ / 4 ≤ V x) with hSdef
  set n : ℝ := (Fintype.card Ω : ℝ) with hn
  have split : ∑ x, V x = ∑ x ∈ S, V x + ∑ x ∈ univ.filter (fun x => ¬ μ / 4 ≤ V x), V x :=
    (sum_filter_add_sum_filter_not univ _ V).symm
  have low : ∑ x ∈ univ.filter (fun x => ¬ μ / 4 ≤ V x), V x ≤ n * (μ / 4) := by
    calc _ ≤ ∑ x ∈ univ.filter (fun x => ¬ μ / 4 ≤ V x), μ / 4 :=
          sum_le_sum (fun x hx => le_of_lt (not_le.mp (mem_filter.mp hx).2))
      _ = ((univ.filter (fun x => ¬ μ / 4 ≤ V x)).card : ℝ) * (μ / 4) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ n * (μ / 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hn]
          exact_mod_cast card_le_univ _
  have cs : (∑ x ∈ S, V x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, V x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) V
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using this
  have sub : ∑ x ∈ S, V x ^ 2 ≤ ∑ x, V x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hS : (3 / 4) * n * μ ≤ ∑ x ∈ S, V x := by linarith
  have h0 : 0 ≤ (3 / 4) * n * μ := by positivity
  have sq := pow_le_pow_left₀ h0 hS 2
  have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have key : (9 / 32 * n) * (2 * n * μ ^ 2) ≤ (S.card : ℝ) * (2 * n * μ ^ 2) := by
    have := (sq.trans cs).trans (mul_le_mul_of_nonneg_left (sub.trans m2) hc)
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := by rw [hn]; positivity
  rcases hn0.eq_or_lt with h | h
  · rw [← h]
    simp
  · exact le_of_mul_le_mul_right key (by positivity)

/-- `Z_j(t) = Σ_i e(t_i/3 + j φ_i)`. -/
def zsum {N : ℕ} (φ : Fin N → ℝ) (t : Fin N → Fin 3) (j : ℕ) : ℂ :=
  ∑ i, phaseExp (((t i : ℕ) : ℝ) / 3 + j * φ i)

theorem zsum_eq {N : ℕ} (φ : Fin N → ℝ) (t : Fin N → Fin 3) (j : ℕ) :
    zsum φ t j = rsum (fun i => phaseExp (j * φ i)) t := by
  unfold zsum rsum
  refine sum_congr rfl (fun i _ => ?_)
  rw [phaseExp_add, mul_comm]

/-- Some `t` makes `|Z_j(t)|² ≥ N/4` for at least `9(H+1)/32` integers `j ≤ H`. -/
theorem many_large {N : ℕ} (hN : 0 < N) (H : ℕ) (φ : Fin N → ℝ) :
    ∃ t : Fin N → Fin 3, (9 / 32 : ℝ) * ((H : ℝ) + 1) ≤
      (((range (H + 1)).filter (fun j => (N : ℝ) / 4 ≤ ‖zsum φ t j‖ ^ 2)).card : ℝ) := by
  classical
  have card : (Fintype.card (Fin N → Fin 3) : ℝ) = 3 ^ N := by simp
  have each : ∀ j, (9 / 32 : ℝ) * 3 ^ N ≤
      ((univ.filter (fun t : Fin N → Fin 3 => (N : ℝ) / 4 ≤ ‖zsum φ t j‖ ^ 2)).card : ℝ) := by
    intro j
    have hw : ∀ i, ‖(fun i => phaseExp (j * φ i)) i‖ = 1 := fun i => phaseExp_norm _
    have := paley (fun t => ‖zsum φ t j‖ ^ 2) (μ := (N : ℝ))
      (by exact_mod_cast hN)
      (by
        rw [card]
        simp_rw [zsum_eq]
        rw [second]
        simp [phaseExp_norm])
      (by
        rw [card]
        simp_rw [zsum_eq, ← pow_mul]
        exact fourth _ hw)
    rwa [card] at this
  have total : ∑ t : Fin N → Fin 3,
        (((range (H + 1)).filter (fun j => (N : ℝ) / 4 ≤ ‖zsum φ t j‖ ^ 2)).card : ℝ) =
      ∑ j ∈ range (H + 1),
        ((univ.filter (fun t : Fin N → Fin 3 => (N : ℝ) / 4 ≤ ‖zsum φ t j‖ ^ 2)).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_comm
  by_contra hne
  push Not at hne
  have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin N → Fin 3)) (fun t _ => hne t)
  have ge : ∑ j ∈ range (H + 1), (9 / 32 : ℝ) * 3 ^ N ≤ ∑ j ∈ range (H + 1),
      ((univ.filter (fun t : Fin N → Fin 3 => (N : ℝ) / 4 ≤ ‖zsum φ t j‖ ^ 2)).card : ℝ) :=
    sum_le_sum (fun j _ => each j)
  rw [total] at lt
  simp only [sum_const, card_range, card_univ, nsmul_eq_mul] at lt ge
  rw [card] at lt
  push_cast at ge lt
  nlinarith

end

end CandidateI.Thin
