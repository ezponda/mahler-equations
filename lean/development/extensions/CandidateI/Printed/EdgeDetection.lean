import CandidateI.Printed.Slopes
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Lemma 5.3 (`edgedetection`): detection near an extreme ray

Article I, Section 5 (`orders.tex`, lines 219 to 227). Fix `p`, write an operator index as `(a, 𝐛)` with
first variable `X_p`, and `L(𝐛) = ∑_{j ≠ p} b_j log j`. Let `σ` be the largest slope `L(𝐛)/a` of the
denominators of the list, attained at `(a₀, 𝐛₀)`, and `𝐯 = 𝐛₀/a₀`. If every nonzero combination of the list
has slope `σ`, there are integers `J, n₀ ≥ 1` such that for `n ≥ n₀` every nonzero combination has a nonzero
operator coefficient at an index with `n - J ≤ a < n` and `‖𝐛 - n𝐯‖ ≤ J`.

Difference in the proof: the printed proof reads one coefficient on a line parallel to the ray, by a
resultant with uniform degree bounds. Here `P` is an irreducible factor of slope `σ` of the reduced
denominator and `N/P` a multiple of the entry. If the coefficients near `(n, n𝐯)` vanish, cutting the
series at `a < n` makes `N` congruent modulo `P` to a polynomial of very negative weight, so `P ∣ N`
(`Slopes.uniform_low`). Uniformity is by finite dimension.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Slopes

variable {S : Alphabet}

theorem entry_le_degree (m : S →₀ ℕ) (q : S) : m q ≤ Finsupp.degree m := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f := fun q => m q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)

theorem degree_le {N : MvPolynomial S K} {δ : ℕ} (hN : N.totalDegree ≤ δ) {m : S →₀ ℕ}
    (hm : N.coeff m ≠ 0) : Finsupp.degree m ≤ δ :=
  (le_totalDegree (mem_support_iff.mpr hm)).trans hN

/-- The support estimate (SE) for `N/P`: the distance to the ray is bounded in terms of the weight. -/
theorem support_estimate {P : MvPolynomial S K} (P0 : P.coeff 0 ≠ 0) {w : S → ℝ} {p : S}
    (slope : ∀ m ∈ P.support, wt w m ≤ 0) {v : S → ℝ}
    (ray : ∀ m ∈ P.support, wt w m = 0 → ∀ q ≠ p, (m q : ℝ) = m p * v q) (δ : ℕ) :
    ∃ κ C W : ℝ, 0 ≤ κ ∧ ∀ N : MvPolynomial S K, N.totalDegree ≤ δ → ∀ H : RowRing S,
      (P : RowRing S) * H = N → ∀ m, MvPowerSeries.coeff m H ≠ 0 →
        wt w m ≤ W ∧ ∀ q ≠ p, |(m q : ℝ) - m p * v q| ≤ κ * (-wt w m) + C := by
  let κ : ℝ := ∑ m ∈ P.support, ∑ q, |(m q : ℝ) - m p * v q| / (-wt w m)
  have term0 (m) (hm : m ∈ P.support) (q : S) : 0 ≤ |(m q : ℝ) - m p * v q| / (-wt w m) :=
    div_nonneg (abs_nonneg _) (neg_nonneg.mpr (slope m hm))
  have hκ : 0 ≤ κ := Finset.sum_nonneg fun m hm => Finset.sum_nonneg fun q _ => term0 m hm q
  have onP (m) (hm : m ∈ P.support) (q : S) (hq : q ≠ p) :
      |(m q : ℝ) - m p * v q| ≤ κ * (-wt w m) := by
    rcases (slope m hm).eq_or_lt with z | neg
    · rw [ray m hm z q hq, sub_self, abs_zero, z, neg_zero, mul_zero]
    · have pos : 0 < -wt w m := neg_pos.mpr neg
      rw [← div_le_iff₀ pos]
      exact (Finset.single_le_sum (f := fun q => |(m q : ℝ) - m p * v q| / (-wt w m))
        (fun q _ => term0 m hm q) (Finset.mem_univ q)).trans
        (Finset.single_le_sum (f := fun m => ∑ q, |(m q : ℝ) - m p * v q| / (-wt w m))
          (fun m hm => Finset.sum_nonneg fun q _ => term0 m hm q) hm)
  let M : AddSubmonoid (S →₀ ℕ) :=
    { carrier := {m | wt w m ≤ 0 ∧ ∀ q ≠ p, |(m q : ℝ) - m p * v q| ≤ κ * (-wt w m)}
      zero_mem' := ⟨(wt_zero w).le, fun q _ => by simp [wt_zero]⟩
      add_mem' := by
        rintro m m' ⟨h1, h2⟩ ⟨h1', h2'⟩
        refine ⟨by rw [wt_add]; linarith, fun q hq => ?_⟩
        have e : ((m + m') q : ℝ) - ((m + m') p : ℕ) * v q =
            ((m q : ℝ) - m p * v q) + ((m' q : ℝ) - m' p * v q) := by
          simp only [Finsupp.add_apply, Nat.cast_add]
          ring
        rw [e, wt_add]
        refine (abs_add_le _ _).trans ((add_le_add (h2 q hq) (h2' q hq)).trans_eq ?_)
        ring }
  have unit : IsUnit (P : RowRing S) := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.mpr ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]
    exact isUnit_iff_ne_zero.mpr P0
  obtain ⟨G, hG⟩ := unit.exists_right_inv
  have suppG : SupportedIn M G := support_inverse (by rw [coeff_coe]; exact P0) hG fun m hm => by
    rw [coeff_coe] at hm
    exact ⟨slope m (mem_support_iff.mpr hm), onP m (mem_support_iff.mpr hm)⟩
  let Λ : ℝ := ∑ q, |w q|
  let V : ℝ := ∑ q, |v q|
  have hV (q : S) : |v q| ≤ V :=
    Finset.single_le_sum (f := fun q => |v q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
  refine ⟨κ, κ * (δ * Λ) + δ * (1 + V), δ * Λ, hκ, fun N hN H hH m hm => ?_⟩
  have eH : H = G * N := by rw [← hH, ← mul_assoc, mul_comm G, hG, one_mul]
  rw [eH, MvPowerSeries.coeff_mul] at hm
  obtain ⟨⟨g, u⟩, hgu, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have e : g + u = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hgu
  obtain ⟨g1, g2⟩ := suppG g (left_ne_zero_of_mul ne)
  have hu : N.coeff u ≠ 0 := by
    have := right_ne_zero_of_mul ne
    rwa [coeff_coe] at this
  have bound (q : S) : (u q : ℝ) ≤ δ :=
    Nat.cast_le.mpr ((entry_le_degree u q).trans (degree_le hN hu))
  have wu : |wt w u| ≤ δ * Λ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (bound q) (abs_nonneg _)
  have wm : wt w m = wt w g + wt w u := by rw [← e, wt_add]
  obtain ⟨wu1, wu2⟩ := abs_le.mp wu
  refine ⟨by linarith, fun q hq => ?_⟩
  have e2 : (m q : ℝ) - m p * v q = ((g q : ℝ) - g p * v q) + ((u q : ℝ) - u p * v q) := by
    rw [← e]
    simp only [Finsupp.add_apply, Nat.cast_add]
    ring
  have h1 : |(u q : ℝ) - u p * v q| ≤ δ * (1 + V) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), mul_add, mul_one]
    exact add_le_add (bound q) (mul_le_mul (bound p) (hV q) (abs_nonneg _) (Nat.cast_nonneg _))
  have h2 : κ * (-wt w g) ≤ κ * (-wt w m) + κ * (δ * Λ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hκ
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  linarith [g2 q hq]

/-- Detection for one irreducible denominator `P`, uniformly in the numerators of bounded degree. -/
theorem window {P : MvPolynomial S K} (hP : Irreducible P) (P0 : P.coeff 0 ≠ 0) {w : S → ℝ} {p : S}
    (hw : ∀ q ≠ p, 0 ≤ w q) (slope : ∀ m ∈ P.support, wt w m ≤ 0) {v : S → ℝ}
    (ray : ∀ m ∈ P.support, wt w m = 0 → ∀ q ≠ p, (m q : ℝ) = m p * v q) {m₀ : S →₀ ℕ}
    (h₀ : m₀ ∈ P.support) (w₀ : wt w m₀ = 0) (pos : 0 < m₀ p) (δ : ℕ) :
    ∃ J : ℕ, ∀ n, J ≤ n → ∀ N : MvPolynomial S K, N.totalDegree ≤ δ → ¬P ∣ N → ∀ H : RowRing S,
      (P : RowRing S) * H = N → ∃ m, MvPowerSeries.coeff m H ≠ 0 ∧ m p < n ∧ n ≤ m p + J ∧
        ∀ q ≠ p, |(m q : ℝ) - n * v q| ≤ J := by
  obtain ⟨κ, C₁, W, hκ, SE⟩ := support_estimate P0 slope ray δ
  obtain ⟨t, uniform⟩ := uniform_low hP p hw slope h₀ w₀ pos δ
  let d := degreeOf p P
  let V : ℝ := ∑ q, |v q|
  have hV (q : S) : |v q| ≤ V :=
    Finset.single_le_sum (f := fun q => |v q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
  have V0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨j, hj⟩ := exists_nat_ge (κ * t + C₁ + d * V)
  refine ⟨j + d + δ + 1, fun n hn N hN nd H hH => ?_⟩
  by_contra! none
  refine nd (uniform N hN ?_)
  have est := SE N hN H hH
  -- the monomials with first exponent less than `n` are finitely many
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ m, MvPowerSeries.coeff m H ≠ 0 → m p < n → ∀ q, m q ≤ b := by
    obtain ⟨b, hb⟩ := exists_nat_ge (n * V + κ * (n * |w p|) + C₁)
    refine ⟨b + n, fun m hm lt q => ?_⟩
    by_cases hq : q = p
    · rw [hq]
      omega
    have mn : (m p : ℝ) ≤ n := Nat.cast_le.mpr lt.le
    have lower : -wt w m ≤ n * |w p| := by
      have e : wt w m = (m p : ℝ) * w p + ∑ q ∈ Finset.univ.erase p, (m q : ℝ) * w q :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
      have rest : 0 ≤ ∑ q ∈ Finset.univ.erase p, (m q : ℝ) * w q :=
        Finset.sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (hw q (Finset.ne_of_mem_erase hq))
      have first : -((m p : ℝ) * w p) ≤ n * |w p| := by
        rw [← mul_neg]
        exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right mn (abs_nonneg _))
      linarith
    have h1 := (abs_le.mp ((est m hm).2 q hq)).2
    have h2 : (m p : ℝ) * v q ≤ n * V :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hV q)) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right mn V0)
    have h3 := mul_le_mul_of_nonneg_left lower hκ
    have : (m q : ℝ) ≤ b := by linarith
    exact (Nat.cast_le.mp this).trans (Nat.le_add_right _ _)
  let top : S →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => b
  let Q : MvPolynomial S K :=
    ∑ m ∈ (Finset.Iic top).filter (fun m => m p < n), monomial m (MvPowerSeries.coeff m H)
  have coeffQ (m : S →₀ ℕ) : Q.coeff m = if m p < n then MvPowerSeries.coeff m H else 0 := by
    change (∑ m ∈ (Finset.Iic top).filter (fun m => m p < n),
      monomial m (MvPowerSeries.coeff m H) : MvPolynomial S K).coeff m = _
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases lt : m p < n
    · rw [ite_eq_left lt]
      split_ifs with h
      · rfl
      · by_contra ne
        refine h (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun q => ?_, lt⟩)
        exact hb m (fun z => ne z.symm) lt q
    · rw [ite_eq_right lt]
      split_ifs with h
      · exact absurd (Finset.mem_filter.mp h).2 lt
      · rfl
  have coeffN (m : S →₀ ℕ) : N.coeff m =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff x.1 * MvPowerSeries.coeff x.2 H := by
    have := congrArg (MvPowerSeries.coeff m) hH
    rw [MvPowerSeries.coeff_mul, coeff_coe] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_coe]
  refine ⟨N - P * Q, Q, by ring, fun m hm => ?_⟩
  rw [coeff_sub, coeff_mul] at hm
  by_cases lt : m p < n
  · -- below the cut the product is `N`
    refine absurd ?_ hm
    rw [coeffN m, sub_eq_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have : x.2 p < n := by
      have e := DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) p
      rw [Finsupp.add_apply] at e
      omega
    rw [coeffQ, ite_eq_left this]
  · have N0 : N.coeff m = 0 := by
      by_contra ne
      have := (entry_le_degree m p).trans (degree_le hN ne)
      omega
    rw [N0, zero_sub, neg_ne_zero] at hm
    obtain ⟨⟨u, r⟩, hur, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hu : u ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul ne)
    have hr : Q.coeff r ≠ 0 := right_ne_zero_of_mul ne
    rw [coeffQ] at hr
    have rn : r p < n := by
      by_contra ge
      exact hr (ite_eq_right ge)
    rw [ite_eq_left rn] at hr
    have e : u + r = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hur
    have ep := DFunLike.congr_fun e p
    rw [Finsupp.add_apply] at ep
    have ud : u p ≤ d := monomial_le_degreeOf p hu
    obtain ⟨q, hq, far⟩ := none r hr rn (by omega)
    have near := (est r hr).2 q hq
    have shift : |(r q : ℝ) - n * v q| ≤ |(r q : ℝ) - r p * v q| + d * V := by
      have e1 : (r q : ℝ) - n * v q = ((r q : ℝ) - r p * v q) + -(((n : ℝ) - r p) * v q) := by ring
      have gap0 : (0 : ℝ) ≤ (n : ℝ) - r p := sub_nonneg.mpr (Nat.cast_le.mpr rn.le)
      have gap : (n : ℝ) - r p ≤ d := by
        have : n ≤ r p + d := by omega
        have : (n : ℝ) ≤ r p + d := by exact_mod_cast this
        linarith
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_neg, abs_mul, abs_of_nonneg gap0]
      exact mul_le_mul gap (hV q) (abs_nonneg _) (Nat.cast_nonneg _)
    have big : κ * t + C₁ + d * V < |(r q : ℝ) - n * v q| := by
      refine (hj.trans ?_).trans_lt far
      exact_mod_cast (by omega : j ≤ j + d + δ + 1)
    have low_r : (t : ℝ) ≤ -wt w r := by
      by_contra lt'
      have := mul_le_mul_of_nonneg_left (not_le.mp lt').le hκ
      linarith
    rw [← e, wt_add]
    linarith [slope u hu]

/-- If all irreducible factors of `A` have only the constant monomial at weight zero, so does `A`. -/
theorem weight_zero_factor {w : S → ℝ} (p : S) (A : MvPolynomial S K) (hA : A.coeff 0 ≠ 0)
    (slope : ∀ m ∈ A.support, wt w m ≤ 0)
    (factors : ∀ P : MvPolynomial S K, Irreducible P → P ∣ A → ∀ m ∈ P.support, wt w m = 0 → m = 0) :
    ∀ m ∈ A.support, wt w m = 0 → m = 0 := by
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd (zero_coeff 0) hA
  | unit u hu =>
    obtain ⟨c, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    intro m hm _
    by_contra ne
    rw [mem_support_iff, coeff_C, ite_eq_right (Ne.symm ne)] at hm
    exact hm rfl
  | mul A P A0 hP ih =>
    have zero : (P * A).coeff 0 = P.coeff 0 * A.coeff 0 := by
      change constantCoeff (P * A) = constantCoeff P * constantCoeff A
      exact map_mul _ _ _
    rw [zero] at hA
    have sP := factor_slope p hP.ne_zero (right_ne_zero_of_mul hA) slope
    have sA := factor_slope p A0 (B := P) (left_ne_zero_of_mul hA) (by rw [mul_comm]; exact slope)
    have hA' := ih (right_ne_zero_of_mul hA) sA fun P' hP' dvd => factors P' hP' (dvd.mul_left _)
    have hP' := factors P hP (dvd_mul_right _ _)
    intro m hm z
    rw [mem_support_iff, coeff_mul] at hm
    obtain ⟨⟨u, r⟩, hur, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hu : u ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul ne)
    have hr : r ∈ A.support := mem_support_iff.mpr (right_ne_zero_of_mul ne)
    have e : u + r = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hur
    rw [← e, wt_add] at z
    have h1 := sP u hu
    have h2 := sA r hr
    rw [← e, hP' u hu (by linarith), hA' r hr (by linarith), add_zero]

end CandidateI.Printed.Slopes
