import CandidateII.Zeros.ValueTransport
import CandidateII.Zeros.Ratios

/-!
# The labels of a relation between the rows of `T_H(x)` (Article II, proof of Proposition 6.5)

Write `b₋ = m^H`, `b₊ = M^H` and `P_b = merged a H b`. In a relation between rows of `T_H(x)` let `n₀`, `n₁` be the least
and the greatest active labels.

* `merged_le`, `maximum`: `b₊` is the greatest index and `P_{b₊} ≠ 0`.
* `min_zero`, `max_zero`: `P_{b₋}(x^{n₀}) = P_{b₊}(x^{n₁}) = 0`.
* `chain`: the descent from an active label to one with `P_{b₋}(x^{n'}) = 0`.
* `LabelBounds a H C s D`: `C` bounds the ratios `n₁/n₀`, `s` the number of steps of the descent and `D` is a common
  multiple of the denominators of the ratios `n'/n₀`.
* `relation_labels`: with `D₀ = D b₋^s`, dividing the labels by their gcd `h` gives labels at most `C D₀`, and the least
  one is at most `D₀`.
* `labelBounds`: explicit constants with these properties (`ratioBound`, `stepBound`, `denomBound`).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II195 II222 II228 II229 Finset
open scoped Classical

section Extremes
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)

theorem merged_le (h b : ℕ) (hb : b ∈ (merged a h).support) : b ≤ M ^ h := by
  induction h generalizing b with
  | zero =>
    simp only [merged, Finsupp.mem_support_iff, Finsupp.single_apply] at hb
    split at hb
    · next e => rw [← e, pow_zero]
    · exact absurd rfl hb
  | succ h ih =>
    rw [Finsupp.mem_support_iff, II229.next] at hb
    obtain ⟨⟨c, d⟩, hd, -⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨hcd, e⟩ := mem_filter.mp hd
    obtain ⟨hc, hd⟩ := mem_product.mp hcd
    rw [← e, pow_succ]
    exact Nat.mul_le_mul (ih c hc) (a.bounds d hd).2

include a in
theorem pos_top : 0 < M := a.pm.trans_le (a.bounds M a.hi).1

theorem maximum (nz : a.A M ≠ 0) (h : ℕ) : merged a h (M ^ h) ≠ 0 := by
  have pM := pos_top a
  induction h with
  | zero => simp [merged]
  | succ h ih =>
    rw [II229.next, Finset.sum_eq_single_of_mem (M ^ h, M)
      (mem_filter.mpr ⟨mem_product.mpr ⟨Finsupp.mem_support_iff.mpr ih, a.hi⟩, (pow_succ M h).symm⟩)]
    · apply mul_ne_zero ih
      rw [← Polynomial.expand_eq_comp_X_pow,
        Polynomial.expand_ne_zero (Nat.mul_pos (pow_pos a.pq h) (pow_pos pM h))]
      exact nz
    rintro ⟨b, d⟩ hb ne
    obtain ⟨hbd, e⟩ := mem_filter.mp hb
    obtain ⟨hb, hd⟩ := mem_product.mp hbd
    have hbM := merged_le a h b hb
    have hdM := (a.bounds d hd).2
    change b * d = M ^ (h + 1) at e
    rw [pow_succ] at e
    have eb : b = M ^ h := by
      by_contra hne
      have h1 : b * d < M ^ h * M := (Nat.mul_le_mul_left b hdM).trans_lt
        (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hbM hne) pM)
      exact h1.ne e
    subst eb
    exact (ne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos pM h) e))).elim

variable {x : K} {H : ℕ} {u : ℕ →₀ K} (hu : ValidRow q u) (z : transportMap a x H u = 0)
include hu z

/-- The column `k` of a relation. -/
theorem column (k : ℕ) :
    ∑ n ∈ u.support, (if n ∣ k then u n * (merged a H (k / n)).eval (x ^ n) else 0) = 0 := by
  have h := DFunLike.congr_fun z k
  rw [transportMap_apply, Finsupp.zero_apply] at h
  refine Eq.trans (sum_congr rfl (fun n hn => ?_)) h
  rw [transportRow_apply a x H (hu n hn).1, mul_ite, mul_zero]

/-- The least active label `n₀` satisfies `P_{b₋}(x^{n₀}) = 0`. -/
theorem min_zero {n₀ : ℕ} (h0 : n₀ ∈ u.support) (hmin : ∀ n ∈ u.support, n₀ ≤ n) :
    (merged a H (m ^ H)).eval (x ^ n₀) = 0 := by
  have hc := column a hu z (n₀ * m ^ H)
  rw [sum_eq_single_of_mem n₀ h0] at hc
  · rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (hu n₀ h0).1] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Finsupp.mem_support_iff.mp h0)
  · intro n hn hne
    split
    · next hd =>
      obtain ⟨c, hc'⟩ := hd
      rw [hc', Nat.mul_div_cancel_left _ (hu n hn).1]
      have : merged a H c = 0 := by
        by_contra h'
        have hcm := (II229.valid a H c (Finsupp.mem_support_iff.mpr h')).2.2
        have hlt : n₀ < n := lt_of_le_of_ne (hmin n hn) (Ne.symm hne)
        have h1 : n₀ * m ^ H < n * c := (Nat.mul_lt_mul_of_pos_right hlt (pow_pos a.pm H)).trans_le
          (Nat.mul_le_mul_left n hcm)
        exact h1.ne hc'
      rw [this, Polynomial.eval_zero, mul_zero]
    · rfl

/-- The greatest active label `n₁` satisfies `P_{b₊}(x^{n₁}) = 0`. -/
theorem max_zero {n₁ : ℕ} (h0 : n₁ ∈ u.support) (hmax : ∀ n ∈ u.support, n ≤ n₁) :
    (merged a H (M ^ H)).eval (x ^ n₁) = 0 := by
  have hc := column a hu z (n₁ * M ^ H)
  rw [sum_eq_single_of_mem n₁ h0] at hc
  · rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (hu n₁ h0).1] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Finsupp.mem_support_iff.mp h0)
  · intro n hn hne
    split
    · next hd =>
      obtain ⟨c, hc'⟩ := hd
      rw [hc', Nat.mul_div_cancel_left _ (hu n hn).1]
      have : merged a H c = 0 := by
        by_contra h'
        have hcm := merged_le a H c (Finsupp.mem_support_iff.mpr h')
        have hlt : n < n₁ := lt_of_le_of_ne (hmax n hn) hne
        have h1 : n * c < n₁ * M ^ H := (Nat.mul_le_mul_left n hcm).trans_lt
          (Nat.mul_lt_mul_of_pos_right hlt (pow_pos (pos_top a) H))
        exact h1.ne hc'.symm
      rw [this, Polynomial.eval_zero, mul_zero]
    · rfl

/-- If `P_{b₋}(x^n) ≠ 0` for an active label `n`, the column `n b₋` receives another contribution, from the active label
`n b₋ / c` with `c > b₋`. -/
theorem descent {n : ℕ} (hn : n ∈ u.support) (ne : (merged a H (m ^ H)).eval (x ^ n) ≠ 0) :
    ∃ n' ∈ u.support, ∃ c, m ^ H < c ∧ n' * c = n * m ^ H := by
  by_contra! none
  have hc := column a hu z (n * m ^ H)
  rw [sum_eq_single_of_mem n hn] at hc
  · rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (hu n hn).1] at hc
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hn) ne hc
  · intro n' hn' hne
    split
    · next hd =>
      obtain ⟨c, hc'⟩ := hd
      rw [hc', Nat.mul_div_cancel_left _ (hu n' hn').1]
      have : merged a H c = 0 := by
        by_contra h'
        rcases (II229.valid a H c (Finsupp.mem_support_iff.mpr h')).2.2.eq_or_lt with h | h
        · rw [← h] at hc'
          exact hne (Nat.eq_of_mul_eq_mul_right (pow_pos a.pm H) hc'.symm)
        · exact none n' hn' c h hc'.symm
      rw [this, Polynomial.eval_zero, mul_zero]
    · rfl

/-- The descent: from every active label `n` one reaches an active label `n'` with `P_{b₋}(x^{n'}) = 0`, and
`n / n' = c / b₋^r` where `r` is the number of steps and `c ≥ (b₋+1)^r`. -/
theorem chain (n : ℕ) (hn : n ∈ u.support) :
    ∃ n' ∈ u.support, ∃ r c, (merged a H (m ^ H)).eval (x ^ n') = 0 ∧
      n * (m ^ H) ^ r = n' * c ∧ (m ^ H + 1) ^ r ≤ c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : (merged a H (m ^ H)).eval (x ^ n) = 0
    · exact ⟨n, hn, 0, 1, h0, by simp, by simp⟩
    obtain ⟨n₁, hn₁, c₁, hc₁, e₁⟩ := descent a hu z hn h0
    have lt : n₁ < n := by
      by_contra! hle
      have h1 : n * m ^ H < n₁ * c₁ := (Nat.mul_lt_mul_of_pos_left hc₁ (hu n hn).1).trans_le
        (Nat.mul_le_mul_right c₁ hle)
      exact h1.ne e₁.symm
    obtain ⟨n', hn', r, c, h, e, hc⟩ := ih n₁ lt hn₁
    refine ⟨n', hn', r + 1, c * c₁, h, ?_, ?_⟩
    · calc n * (m ^ H) ^ (r + 1) = n * m ^ H * (m ^ H) ^ r := by ring
        _ = n₁ * (m ^ H) ^ r * c₁ := by rw [← e₁]; ring
        _ = n' * (c * c₁) := by rw [e]; ring
    · rw [pow_succ]
      exact Nat.mul_le_mul hc hc₁

end Extremes

section Bounds
variable {K : Type} [Field K] [Algebra K ℂ] {q m M : ℕ} (a : Alphabet K q m M)

/-- The constants of the proof of Proposition 6.5: `C` bounds the ratio of the greatest and the least labels, `s` the
number of steps of the descent, and `D` is a multiple of the denominators of the ratios of the labels at which `P_{b₋}`
vanishes. They depend only on the equation. -/
structure LabelBounds (H C s D : ℕ) : Prop where
  pos : 0 < D
  ratio : ∀ t : K, disk t → ∀ i j : ℕ, 0 < i → (merged a H (m ^ H)).eval (t ^ i) = 0 →
    (merged a H (M ^ H)).eval (t ^ j) = 0 → 0 < j → j ≤ C * i
  steps : ∀ r : ℕ, (m ^ H + 1) ^ r ≤ C * (m ^ H) ^ r → r ≤ s
  denom : ∀ t : K, disk t → ∀ i j : ℕ, 0 < i → 0 < j → i.Coprime j →
    (merged a H (m ^ H)).eval (t ^ i) = 0 → (merged a H (m ^ H)).eval (t ^ j) = 0 → j ∣ D

/-- **The labels of a relation** (proof of Proposition 6.5). With `D₀ = D b₋^s`: for a nonzero relation between the rows of
`T_H(x)` the gcd `h` of the active labels is prime to `q`, the least label `n₀` satisfies `P_{b₋}(x^{n₀}) = 0` and
`n₀ ≤ h D₀`, and all labels are at most `h C D₀`. -/
theorem relation_labels {H C s D : ℕ} (b : LabelBounds a H C s D) {x : K} (hx : disk x) {u : ℕ →₀ K}
    (hu : ValidRow q u) (ne : u ≠ 0) (z : transportMap a x H u = 0) :
    ∃ h, 0 < h ∧ h.Coprime q ∧ (∀ n ∈ u.support, h ∣ n) ∧
      (∃ n₀ ∈ u.support, n₀ ≤ h * (D * (m ^ H) ^ s) ∧ (merged a H (m ^ H)).eval (x ^ n₀) = 0) ∧
      ∀ n ∈ u.support, n ≤ h * (C * (D * (m ^ H) ^ s)) := by
  have nemp := Finsupp.support_nonempty_iff.mpr ne
  obtain ⟨n₀, h0, hmin⟩ := exists_min_image u.support id nemp
  obtain ⟨n₁, h1, hmax⟩ := exists_max_image u.support id nemp
  have z0 := min_zero a hu z h0 hmin
  have z1 := max_zero a hu z h1 hmax
  have r01 : n₁ ≤ C * n₀ := b.ratio x hx n₀ n₁ (hu n₀ h0).1 z0 z1 (hu n₁ h1).1
  have le (n : ℕ) (hn : n ∈ u.support) (n' : ℕ) (hn' : n' ∈ u.support) : n ≤ C * n' :=
    (hmax n hn).trans (r01.trans (Nat.mul_le_mul_left C (hmin n' hn')))
  have key (n : ℕ) (hn : n ∈ u.support) : n₀ ∣ n * (D * (m ^ H) ^ s) := by
    obtain ⟨n', hn', r, c, hz, e, hc⟩ := chain a hu z n hn
    have p' := (hu n' hn').1
    have hr : r ≤ s := by
      apply b.steps r
      refine Nat.le_of_mul_le_mul_left ?_ p'
      calc n' * (m ^ H + 1) ^ r ≤ n' * c := Nat.mul_le_mul_left n' hc
        _ = n * (m ^ H) ^ r := e.symm
        _ ≤ C * n' * (m ^ H) ^ r := Nat.mul_le_mul_right _ (le n hn n' hn')
        _ = n' * (C * (m ^ H) ^ r) := by ring
    have d1 : n' ∣ n * (m ^ H) ^ s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      exact ⟨c * (m ^ H) ^ k, by rw [pow_add, ← mul_assoc, e]; ring⟩
    have d2 : n₀ ∣ n' * D := by
      obtain ⟨g, i, j, hg, cop, hi, hj⟩ := Nat.exists_coprime' (m := n') (n := n₀)
        (Nat.gcd_pos_of_pos_left _ p')
      have pi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hi; omega)
      have pj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; have := (hu n₀ h0).1; simp at hj; omega)
      have hd : j ∣ D := b.denom (x ^ g) (disk_pow hx g hg) i j pi pj cop
        (by rw [← pow_mul, mul_comm g i, ← hi]; exact hz)
        (by rw [← pow_mul, mul_comm g j, ← hj]; exact z0)
      obtain ⟨w, hw⟩ := hd
      exact ⟨i * w, by rw [hi, hj, hw]; ring⟩
    calc n₀ ∣ n' * D := d2
      _ ∣ n * (m ^ H) ^ s * D := Nat.mul_dvd_mul_right d1 D
      _ = n * (D * (m ^ H) ^ s) := by ring
  let h := u.support.gcd id
  have hd (n : ℕ) (hn : n ∈ u.support) : h ∣ n := gcd_dvd (f := id) hn
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos (hd n₀ h0) (hu n₀ h0).1
  have bpos : 0 < D * (m ^ H) ^ s := Nat.mul_pos b.pos (pow_pos (pow_pos a.pm H) s)
  have small : n₀ ≤ h * (D * (m ^ H) ^ s) := by
    refine Nat.le_of_dvd (Nat.mul_pos hpos bpos) ?_
    have := dvd_gcd (s := u.support) (f := fun n => n * (D * (m ^ H) ^ s)) key
    rwa [Finset.gcd_mul_right, normalize_eq] at this
  refine ⟨h, hpos, Nat.Coprime.coprime_dvd_left (hd n₀ h0) (hu n₀ h0).2, hd, ⟨n₀, h0, small, z0⟩, ?_⟩
  intro n hn
  calc n ≤ C * n₀ := le n hn n₀ h0
    _ ≤ C * (h * (D * (m ^ H) ^ s)) := Nat.mul_le_mul_left C small
    _ = h * (C * (D * (m ^ H) ^ s)) := by ring

/-- The points at which `P` vanishes, as complex numbers. -/
def pointRoots (P : Polynomial K) : Finset ℂ :=
  (P.roots.toFinset.filter disk).image (algebraMap K ℂ)

theorem mem_pointRoots {P : Polynomial K} (hP : P ≠ 0) {y : K} (hy : disk y) (h : P.eval y = 0) :
    algebraMap K ℂ y ∈ pointRoots P :=
  mem_image_of_mem _ (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h), hy⟩)

/-- `C₀`: the least integer that is at least `log|y'| / log|y|` for all roots `y` of `P_{b₋}` and `y'` of `P_{b₊}` in the
punctured disc (`0` if there are none). -/
def ratioBound (H : ℕ) : ℕ :=
  (pointRoots (merged a H (m ^ H)) ×ˢ pointRoots (merged a H (M ^ H))).sup
    (fun w => ⌈Real.log ‖w.2‖ / Real.log ‖w.1‖⌉₊)

/-- `⌊log C₀ / log(1 + 1/b₋)⌋`, the bound for the number of steps of the descent. -/
def stepBound (H : ℕ) : ℕ :=
  ⌊Real.log (ratioBound a H) / Real.log (1 + 1 / ((m ^ H : ℕ) : ℝ))⌋₊

/-- The least common multiple of the denominators of the reduced ratios between two roots of `P_{b₋}`. -/
def denomBound (H : ℕ) : ℕ :=
  (pointRoots (merged a H (m ^ H)) ×ˢ pointRoots (merged a H (m ^ H))).lcm (fun w => ratioDen w.1 w.2)

/-- The explicit constants satisfy `LabelBounds`. -/
theorem labelBounds (lo : a.A m ≠ 0) (hi : a.A M ≠ 0) (H : ℕ) :
    LabelBounds a H (ratioBound a H) (stepBound a H) (denomBound a H) := by
  have nlo := II229.minimum a lo H
  have nhi := maximum a hi H
  have norm {t : K} (ht : disk t) : 0 < ‖algebraMap K ℂ t‖ ∧ ‖algebraMap K ℂ t‖ < 1 := ht
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun w _ => (ratioDen_pos _ _).ne'), ?_, ?_, ?_⟩
  · intro t ht i j pi zi zj pj
    have h1 := mem_pointRoots nlo (disk_pow ht i pi) zi
    have h2 := mem_pointRoots nhi (disk_pow ht j pj) zj
    have hm := mem_product (p := (algebraMap K ℂ (t ^ i), algebraMap K ℂ (t ^ j))).mpr ⟨h1, h2⟩
    have h3 := le_sup (f := fun w : ℂ × ℂ => ⌈Real.log ‖w.2‖ / Real.log ‖w.1‖⌉₊) hm
    simp only [map_pow] at h3
    rw [ratio_eq (norm ht).1 (norm ht).2 j pi] at h3
    have h4 : (j : ℝ) / i ≤ ratioBound a H := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    rw [div_le_iff₀ (Nat.cast_pos.mpr pi)] at h4
    exact_mod_cast h4
  · intro r hr
    have pb : (0 : ℝ) < ((m ^ H : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos a.pm H)
    have hl : 0 < Real.log (1 + 1 / ((m ^ H : ℕ) : ℝ)) :=
      Real.log_pos (by have := one_div_pos.mpr pb; linarith)
    apply Nat.le_floor
    rw [le_div_iff₀ hl, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have h1 : (1 + 1 / ((m ^ H : ℕ) : ℝ)) = (((m ^ H : ℕ) : ℝ) + 1) / ((m ^ H : ℕ) : ℝ) := by
      field_simp
    rw [h1, div_pow, div_le_iff₀ (pow_pos pb r)]
    exact_mod_cast hr
  · intro t ht i j pi pj cop zi zj
    have h1 := mem_pointRoots nlo (disk_pow ht i pi) zi
    have h2 := mem_pointRoots nlo (disk_pow ht j pj) zj
    have hm := mem_product (p := (algebraMap K ℂ (t ^ i), algebraMap K ℂ (t ^ j))).mpr ⟨h1, h2⟩
    have h3 := dvd_lcm (f := fun w : ℂ × ℂ => ratioDen w.1 w.2) hm
    simp only [map_pow] at h3
    rwa [ratioDen_eq (norm ht).1 (norm ht).2 pj cop] at h3

end Bounds

end CandidateII.Zeros
