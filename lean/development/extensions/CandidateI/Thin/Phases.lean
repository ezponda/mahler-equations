import CandidateI.Thin.Packets
import ArticleOne.I4ContactoAngleFejerMass

/-!
# Simultaneous phases (the Fejér step of Lemma `thinphase`)

Article I-R9, Section `thinphasesec`. The printed proof integrates over `ℝ/ℤ` the product
`Φ_{Q₀}(t − θ₀) ∏_i Φ_{Q_i}(D_i t)` of normalized powers of Fejér kernels, uses (NR) to
see that only the constant Fourier term survives, and concludes that the box
`‖t − θ₀‖ ≤ H^{-σ}`, `‖D_i t‖ ≤ H^{β_i − 1 − σ}` has positive measure.

Here the integral is replaced by the average over the points `k/P`, `0 ≤ k < P`, with
`P` larger than every frequency that occurs, and the normalized kernels by
`|A_Q(x)|^{2w}`, `A_Q(x) = Q^{-1} Σ_{a<Q} e(ax)` (`I4Contacto.Angles.phaseAverage`).
Writing `A_Q(x)^w` as a sum over `a ∈ [0,Q)^w`, the average of
`|∏_i A_{Q_i}(D_i t − θ_i)^w|²` is `∏_i Q_i^{-2w}` times the number of pairs `(a, b)`
whose frequencies satisfy `Σ_i (s_i(a) − s_i(b)) D_i = 0`, provided the phase
`Σ_i (s_i(a) − s_i(b)) θ_i` vanishes on these pairs (the abstract form of (NR) used
here, `NR`). That number is at least the number of pairs with equal frequency vectors,
which by Cauchy–Schwarz (`I4Contacto.Angles.pairMean_collision`) is at least
`∏_i Q_i^{2w} / ∏_i (w(Q_i − 1) + 1)`. Outside the box some factor is at most
`(2Q_iρ_i)^{-w}` (`I4Contacto.Angles.phaseAverage_gap`). Hence (`phases_box`): if
`∏_j (w(Q_j − 1) + 1) < (2Q_iρ_i)^{2w}` for every `i`, some `k/P` lies in the open box.

No integral, sine bound or normalization of the kernel is needed.
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Real Finset I4Contacto.Angles

noncomputable section

/-- `e(x) = 1` only at integers. -/
theorem pe_eq_one {x : ℝ} (h : phaseExp x = 1) : x = ((round x : ℤ) : ℝ) := by
  have g := phaseExp_gap x
  rw [h, sub_self, norm_zero] at g
  have h0 : circleDistance x = 0 := le_antisymm (by linarith) (cd_nonneg x)
  unfold circleDistance at h0
  linarith [abs_eq_zero.mp h0]

/-- Orthogonality on `ℤ/P`. -/
theorem root_sum {P : ℕ} (hP : 0 < P) (n : ℤ) :
    ∑ k : Fin P, phaseExp ((n : ℝ) * ((k : ℕ) : ℝ) / P) =
      if (P : ℤ) ∣ n then (P : ℂ) else 0 := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  set z := phaseExp ((n : ℝ) / P) with hz
  have hk : ∀ k : Fin P, phaseExp ((n : ℝ) * ((k : ℕ) : ℝ) / P) = z ^ (k : ℕ) := by
    intro k
    rw [hz, ← phaseExp_nat_mul]
    congr 1
    ring
  simp_rw [hk]
  rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k) P]
  by_cases h : (P : ℤ) ∣ n
  · rw [ite_eq_left h]
    obtain ⟨s, rfl⟩ := h
    have : z = 1 := by
      rw [hz]
      have e : ((((P : ℤ) * s : ℤ)) : ℝ) / P = ((s : ℤ) : ℝ) := by
        push_cast
        field_simp
      rw [e]
      exact phaseExp_int s
    simp [this]
  · rw [ite_eq_right h]
    have zP : z ^ P = 1 := by
      rw [hz, ← phaseExp_nat_mul, show (P : ℝ) * ((n : ℝ) / P) = ((n : ℤ) : ℝ) by field_simp]
      exact phaseExp_int n
    have z1 : z ≠ 1 := by
      intro e
      have e2 := pe_eq_one (x := (n : ℝ) / P) (by rw [← hz]; exact e)
      apply h
      refine ⟨round ((n : ℝ) / P), ?_⟩
      have : (n : ℝ) = P * ((round ((n : ℝ) / P) : ℤ) : ℝ) := by
        rw [← e2]
        field_simp
      exact_mod_cast this
    have key := geom_sum_mul z P
    rw [zP, sub_self] at key
    exact (mul_eq_zero.mp key).resolve_right (sub_ne_zero.mpr z1)

/-- `A_Q(x)^w = Q^{-w} Σ_{a ∈ [0,Q)^w} e((Σ_k a_k) x)`. -/
theorem avg_pow (Q w : ℕ) (x : ℝ) :
    phaseAverage Q x ^ w = ((Q : ℂ)⁻¹) ^ w *
      ∑ a : Fin w → Fin Q, phaseExp ((∑ k, ((a k : ℕ) : ℝ)) * x) := by
  unfold phaseAverage
  rw [Complex.real_smul, mul_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  rw [← Fin.prod_const w (∑ a : Fin Q, phaseExp (((a : ℕ) : ℝ) * x)),
    Fintype.prod_sum (fun (_ : Fin w) (b : Fin Q) => phaseExp (((b : ℕ) : ℝ) * x))]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← phaseExp_sum', sum_mul]

section Kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product `∏_i A_{Q_i}(D_i t − θ_i)^w`. -/
def kernel (Q : ι → ℕ) (D : ι → ℤ) (θ : ι → ℝ) (w : ℕ) (t : ℝ) : ℂ :=
  ∏ i, phaseAverage (Q i) ((D i : ℝ) * t - θ i) ^ w

/-- The frequency `Σ_k a_{i,k}` of a tuple. -/
def freq {Q : ι → ℕ} {w : ℕ} (a : (i : ι) → Fin w → Fin (Q i)) (i : ι) : ℕ :=
  ∑ k, (a i k : ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem freq_le {Q : ι → ℕ} {w : ℕ} (a : (i : ι) → Fin w → Fin (Q i)) (i : ι) :
    freq a i ≤ w * (Q i - 1) := by
  unfold freq
  calc ∑ k, (a i k : ℕ) ≤ ∑ _k : Fin w, (Q i - 1) :=
        sum_le_sum (fun k _ => by have := (a i k).isLt; omega)
    _ = w * (Q i - 1) := by simp

/-- The coefficient `∏_i Q_i^{-w}`. -/
def coef (Q : ι → ℕ) (w : ℕ) : ℝ := ∏ i, ((Q i : ℝ)⁻¹) ^ w

/-- The integer frequency `Σ_i (s_i(a) − s_i(b)) D_i`. -/
def nfreq {Q : ι → ℕ} {w : ℕ} (D : ι → ℤ) (a b : (i : ι) → Fin w → Fin (Q i)) : ℤ :=
  ∑ i, ((freq a i : ℤ) - freq b i) * D i

/-- The phase `Σ_i (s_i(a) − s_i(b)) θ_i`. -/
def pfreq {Q : ι → ℕ} {w : ℕ} (θ : ι → ℝ) (a b : (i : ι) → Fin w → Fin (Q i)) : ℝ :=
  ∑ i, ((freq a i : ℝ) - freq b i) * θ i

theorem kernel_eq (Q : ι → ℕ) (D : ι → ℤ) (θ : ι → ℝ) (w : ℕ) (t : ℝ) :
    kernel Q D θ w t = (coef Q w : ℂ) * ∑ a : (i : ι) → Fin w → Fin (Q i),
      phaseExp (∑ i, (freq a i : ℝ) * ((D i : ℝ) * t - θ i)) := by
  unfold kernel coef
  simp_rw [avg_pow]
  rw [prod_mul_distrib, Complex.ofReal_prod]
  simp only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  rw [Fintype.prod_sum (fun (i : ι) (b : Fin w → Fin (Q i)) =>
      phaseExp ((∑ k, ((b k : ℕ) : ℝ)) * ((D i : ℝ) * t - θ i)))]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← phaseExp_sum']
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  unfold freq
  rw [Nat.cast_sum]

theorem kernel_sq (Q : ι → ℕ) (D : ι → ℤ) (θ : ι → ℝ) (w : ℕ) (t : ℝ) :
    ((‖kernel Q D θ w t‖ ^ 2 : ℝ) : ℂ) = ((coef Q w ^ 2 : ℝ) : ℂ) *
      ∑ a : (i : ι) → Fin w → Fin (Q i), ∑ b : (i : ι) → Fin w → Fin (Q i),
        phaseExp ((nfreq D a b : ℝ) * t - pfreq θ a b) := by
  have h : ((‖kernel Q D θ w t‖ ^ 2 : ℝ) : ℂ) =
      kernel Q D θ w t * (starRingEnd ℂ) (kernel Q D θ w t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, kernel_eq, map_mul, Complex.conj_ofReal, map_sum, mul_mul_mul_comm, sum_mul_sum]
  have hc : (coef Q w : ℂ) * (coef Q w : ℂ) = ((coef Q w ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc]
  congr 1
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  rw [← phaseExp_neg, ← phaseExp_add]
  congr 1
  simp only [nfreq, pfreq]
  push_cast
  rw [sum_mul, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  ring

theorem avg_sq {P : ℕ} (hP : 0 < P) (Q : ι → ℕ) (D : ι → ℤ) (θ : ι → ℝ) (w : ℕ) :
    ((∑ k : Fin P, ‖kernel Q D θ w (((k : ℕ) : ℝ) / P)‖ ^ 2 : ℝ) : ℂ) =
      ((coef Q w ^ 2 : ℝ) : ℂ) *
        ∑ a : (i : ι) → Fin w → Fin (Q i), ∑ b : (i : ι) → Fin w → Fin (Q i),
          phaseExp (-pfreq θ a b) * (if (P : ℤ) ∣ nfreq D a b then (P : ℂ) else 0) := by
  rw [Complex.ofReal_sum]
  simp_rw [kernel_sq]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  rw [← root_sum hP, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← phaseExp_add]
  congr 1
  ring

omit [DecidableEq ι] in
theorem term_eval {P : ℕ} {Q : ι → ℕ} {w : ℕ} (D : ι → ℤ) (θ : ι → ℝ)
    (a b : (i : ι) → Fin w → Fin (Q i)) (hn : |nfreq D a b| < P)
    (hz : nfreq D a b = 0 → pfreq θ a b = 0) :
    phaseExp (-pfreq θ a b) * (if (P : ℤ) ∣ nfreq D a b then (P : ℂ) else 0) =
      (((if nfreq D a b = 0 then (1 : ℝ) else 0) * P : ℝ) : ℂ) := by
  by_cases h0 : nfreq D a b = 0
  · have hd : (P : ℤ) ∣ nfreq D a b := by rw [h0]; exact dvd_zero _
    rw [ite_eq_left hd, ite_eq_left h0, hz h0, neg_zero, phaseExp_zero, one_mul]
    push_cast
    ring
  · have hd : ¬ (P : ℤ) ∣ nfreq D a b := fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd hn)
    rw [ite_eq_right hd, ite_eq_right h0, mul_zero]
    push_cast
    ring

theorem count_lower (Q : ι → ℕ) (hQ : ∀ i, 0 < Q i) (D : ι → ℤ) (w : ℕ) :
    (∏ i, ((w * (Q i - 1) + 1 : ℕ) : ℝ))⁻¹ ≤ coef Q w ^ 2 *
      ∑ a : (i : ι) → Fin w → Fin (Q i), ∑ b : (i : ι) → Fin w → Fin (Q i),
        (if nfreq D a b = 0 then (1 : ℝ) else 0) := by
  classical
  let key : ((i : ι) → Fin w → Fin (Q i)) → ((i : ι) → Fin (w * (Q i - 1) + 1)) :=
    fun a i => ⟨freq a i, Nat.lt_succ_of_le (freq_le a i)⟩
  have : Nonempty ((i : ι) → Fin w → Fin (Q i)) := ⟨fun i _ => ⟨0, hQ i⟩⟩
  have h := pairMean_collision key
  have cβ : (Fintype.card ((i : ι) → Fin (w * (Q i - 1) + 1)) : ℝ) =
      ∏ i, ((w * (Q i - 1) + 1 : ℕ) : ℝ) := by
    rw [Fintype.card_pi]
    push_cast
    simp
  have cα : coef Q w = ((Fintype.card ((i : ι) → Fin w → Fin (Q i)) : ℝ))⁻¹ := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin]
    unfold coef
    push_cast
    rw [← prod_inv_distrib]
    simp [inv_pow]
  rw [cβ] at h
  refine h.trans ?_
  unfold pairMean
  rw [cα]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) (sq_nonneg _)
  dsimp only
  by_cases hk : key a = key b
  · have hn : nfreq D a b = 0 := by
      unfold nfreq
      refine sum_eq_zero (fun i _ => ?_)
      have e := congrArg (fun v => ((v i : Fin _) : ℕ)) hk
      simp only [key] at e
      rw [e, sub_self, zero_mul]
    rw [ite_eq_left hk, ite_eq_left hn]
  · rw [ite_eq_right hk]
    split <;> norm_num

theorem kernel_le (Q : ι → ℕ) (hQ : ∀ i, 0 < Q i) (D : ι → ℤ) (θ : ι → ℝ) (w : ℕ) (t : ℝ)
    (i : ι) : ‖kernel Q D θ w t‖ ≤ ‖phaseAverage (Q i) ((D i : ℝ) * t - θ i)‖ ^ w := by
  unfold kernel
  rw [norm_prod, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [norm_pow]
  have h1 : ∏ j ∈ univ.erase i, ‖phaseAverage (Q j) ((D j : ℝ) * t - θ j)‖ ^ w ≤ 1 :=
    prod_le_one₀ (fun j _ => by positivity)
      (fun j _ => pow_le_one₀ (norm_nonneg _) (phaseAverage_unit (hQ j) _))
  calc _ ≤ ‖phaseAverage (Q i) ((D i : ℝ) * t - θ i)‖ ^ w * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

/-- **Simultaneous phases, discrete form.** Under the abstract no-relation hypothesis `NR`
and `P` larger than every frequency, some `k/P` lies in the open box
`‖D_i t − θ_i‖ < ρ_i` as soon as `∏_j (w(Q_j − 1) + 1) < (2Q_iρ_i)^{2w}` for every `i`. -/
theorem phases_box (Q : ι → ℕ) (hQ : ∀ i, 0 < Q i) (D : ι → ℤ) (θ : ι → ℝ) (w : ℕ) {P : ℕ}
    (hP : 0 < P) (hPbig : ∑ i, ((w * (Q i - 1) : ℕ) : ℤ) * |D i| < P)
    (NR : ∀ h : ι → ℤ, (∀ i, |h i| ≤ ((w * (Q i - 1) : ℕ) : ℤ)) → ∑ i, h i * D i = 0 →
      ∑ i, (h i : ℝ) * θ i = 0)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hbig : ∀ i, ∏ j, ((w * (Q j - 1) + 1 : ℕ) : ℝ) < (2 * Q i * ρ i) ^ (2 * w)) :
    ∃ k : ℕ, k < P ∧ ∀ i, circleDistance ((D i : ℝ) * ((k : ℝ) / P) - θ i) < ρ i := by
  classical
  set M : ℝ := ∏ j, ((w * (Q j - 1) + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := prod_pos (fun j _ => by positivity)
  have hb : ∀ (a b : (i : ι) → Fin w → Fin (Q i)) (i : ι),
      |((freq a i : ℤ) - freq b i)| ≤ ((w * (Q i - 1) : ℕ) : ℤ) := by
    intro a b i
    have h1 := freq_le a i
    have h2 := freq_le b i
    set m := w * (Q i - 1)
    rw [abs_le]
    constructor <;> omega
  have hn : ∀ a b : (i : ι) → Fin w → Fin (Q i), |nfreq D a b| < P := by
    intro a b
    refine lt_of_le_of_lt ?_ hPbig
    unfold nfreq
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb a b i) (abs_nonneg _)
  have hz : ∀ a b : (i : ι) → Fin w → Fin (Q i), nfreq D a b = 0 → pfreq θ a b = 0 := by
    intro a b h0
    have := NR (fun i => (freq a i : ℤ) - freq b i) (hb a b) h0
    unfold pfreq
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hsum : (∑ k : Fin P, ‖kernel Q D θ w (((k : ℕ) : ℝ) / P)‖ ^ 2) =
      coef Q w ^ 2 * (∑ a : (i : ι) → Fin w → Fin (Q i), ∑ b : (i : ι) → Fin w → Fin (Q i),
        (if nfreq D a b = 0 then (1 : ℝ) else 0)) * P := by
    apply Complex.ofReal_injective
    rw [avg_sq hP, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl (fun a _ => ?_)
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl (fun b _ => ?_)
    rw [term_eval D θ a b (hn a b) (hz a b), Complex.ofReal_mul]
  have hlow : (P : ℝ) * M⁻¹ ≤ ∑ k : Fin P, ‖kernel Q D θ w (((k : ℕ) : ℝ) / P)‖ ^ 2 := by
    rw [hsum]
    have := count_lower Q hQ D w
    rw [← hM] at this
    have hP' : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k : Fin P, M⁻¹ ≤ ‖kernel Q D θ w (((k : ℕ) : ℝ) / P)‖ ^ 2 := by
    by_contra hne
    push Not at hne
    have hne' : (univ : Finset (Fin P)).Nonempty := ⟨⟨0, hP⟩, mem_univ _⟩
    have lt := sum_lt_sum_of_nonempty hne' (fun k _ => hne k)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lt
    linarith
  refine ⟨k, k.isLt, fun i => ?_⟩
  by_contra hfar
  push Not at hfar
  have hQi : (0 : ℝ) < Q i := by exact_mod_cast hQ i
  have h1 := phaseAverage_gap (hQ i) (hρ i) hfar
  have h2 := (kernel_le Q hQ D θ w (((k : ℕ) : ℝ) / P) i).trans
    (pow_le_pow_left₀ (norm_nonneg _) h1 w)
  have h3 : ‖kernel Q D θ w (((k : ℕ) : ℝ) / P)‖ ^ 2 ≤ ((1 / (2 * (Q i : ℝ) * ρ i)) ^ w) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : ((1 / (2 * (Q i : ℝ) * ρ i)) ^ w) ^ 2 = ((2 * Q i * ρ i) ^ (2 * w))⁻¹ := by
    rw [← pow_mul, one_div, inv_pow, mul_comm w 2]
  have h5 : ((2 * (Q i : ℝ) * ρ i) ^ (2 * w))⁻¹ < M⁻¹ :=
    inv_strictAnti₀ hM0 (hbig i)
  linarith

end Kernel

end

end CandidateI.Thin
