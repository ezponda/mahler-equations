import Exact.Cyclotomic
import Exact.Recurrence
import Exact.Bridge

/-! Absolute convergence directly from the least dilation of the scalar operator.
This argument also applies when the constant coefficient vanishes. -/
noncomputable section
namespace ArticleI

theorem rhsBound {R : Series} (h : Converges R) {s : ℝ} (hs : 0 < s) (ht : s < 1)
    {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ‖component R (m*n)‖ * s^n ≤ A := by
  let r := s ^ (m : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hs _
  have lt : r < 1 := Real.rpow_lt_one hs.le ht (by positivity)
  have he : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have sum := h r (he.trans_lt lt)
  refine ⟨∑' i, ‖term R r i‖,tsum_nonneg (fun _ => norm_nonneg _),?_⟩
  intro n
  have e := sum.le_tsum (m*n) (fun _ _ => norm_nonneg _)
  have eq : r^m = s := Real.rpow_inv_natCast_pow hs.le hm.ne'
  rw [term,norm_mul,norm_pow,he,pow_mul,eq] at e
  exact e

theorem dilateBound {s B : ℝ} {m j n k : ℕ} {f : Series}
    (hs : 0 < s) (ht : s < 1) (hb : 0 ≤ B)
    (hj : m < j) (hn : (m+1)*k ≤ n) (hk : 0 < k)
    (ih : ∀ i < n, ‖component f i‖ * s^i ≤ B) :
    ‖component (V j f) (m*n)‖ * s^n ≤ B * s^k := by
  have lt := earlierIndex hj hn
  unfold component V
  rw [PowerSeries.coeff_mk]
  split
  · let i := m*n/j
    change ‖component f i‖ * s^n ≤ _
    calc
      _ ≤ ‖component f i‖ * s^(i+k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le ht.le lt) (norm_nonneg _)
      _ ≤ B * s^k := by
        rw [pow_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih i (by unfold i; omega)) (by positivity)
  · rw [map_zero,norm_zero,zero_mul]
    positivity

theorem coefficientBound {S : Alphabet} {f : Series} {P : MvPolynomial S K}
    (hs : PrimeSet S) (hp : P ≠ 0) (h : Converges (applyOp S P f))
    {s : ℝ} (pos : 0 < s) (lt : s < 1) :
    ∃ B : ℝ, ∀ n : ℕ, ‖component f n‖ * s^n ≤ B := by
  obtain ⟨a,ha,hm,hl,eq⟩ := atMinimum hs hp
  let m := index S a
  let T := P.support.erase a
  let c := ‖embed (P.coeff a)‖
  let W := ∑ j ∈ T, ‖embed (P.coeff j)‖
  have hc : 0 < c := norm_pos_iff.mpr ((_root_.map_ne_zero embed).mpr
    (MvPolynomial.mem_support_iff.mp ha))
  have hw : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨A,hA,hR⟩ := rhsBound h pos lt hm
  obtain ⟨k₀,hk₀⟩ := exists_pow_lt_of_lt_one (show 0 < (c/2)/(W+1) by positivity) lt
  let k := k₀+1
  have hk : 0 < k := by unfold k; omega
  have tiny : W * s^k ≤ c / 2 := by
    have e := (lt_div_iff₀ (show 0 < W+1 by positivity)).mp hk₀
    rw [mul_comm] at e
    exact le_trans (mul_le_mul (by linarith : W ≤ W+1)
      (pow_le_pow_of_le_one pos.le lt.le (show k₀ ≤ k by unfold k; omega))
      (by positivity) (by positivity)) e.le
  let t := (m+1)*k
  let base := ∑ i ∈ Finset.range t, ‖component f i‖ * s^i
  let B := 2*A/c + base
  have basePos : 0 ≤ base := Finset.sum_nonneg fun _ _ => by positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have room : 2*A ≤ c*B := by
    rw [show B = 2*A/c + base from rfl, mul_add,mul_div_cancel₀ _ hc.ne']
    exact le_add_of_nonneg_right (mul_nonneg hc.le basePos)
  refine ⟨B,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < t
    · exact le_trans (Finset.single_le_sum (f := fun i => ‖component f i‖ * s^i)
        (fun i _ => by positivity) (Finset.mem_range.mpr small))
        (le_add_of_nonneg_left (by positivity : 0 ≤ 2*A/c))
    let g (j : S →₀ ℕ) := embed (P.coeff j) * component (V (index S j) f) (m*n)
    have tail : ‖∑ j ∈ T, g j‖ * s^n ≤ W * (B * s^k) := by
      apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le T g) (pow_nonneg pos.le _))
      unfold W
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [show g j = _ from rfl,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (dilateBound pos lt hb (hl j hj) (le_of_not_gt small) hk ih) (norm_nonneg _)
    apply le_of_mul_le_mul_left _ hc
    calc
      c * (‖component f n‖ * s^n) =
          ‖component (applyOp S P f) (m*n) - ∑ j ∈ T, g j‖ * s^n := by
        unfold c
        rw [← mul_assoc,← norm_mul,eq]
      _ ≤ ‖component (applyOp S P f) (m*n)‖ * s^n + ‖∑ j ∈ T, g j‖ * s^n := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ ≤ A + W * (B * s^k) := add_le_add (hR n) tail
      _ ≤ c * B := by
        have hsmall := mul_le_mul_of_nonneg_right tiny hb
        rw [mul_left_comm W,← mul_assoc B,mul_comm B W]
        nlinarith

theorem converges {S : Alphabet} {f : Series} (h : SolutionOn S f) : Converges f := by
  obtain ⟨hs,_,P,hp,hr⟩ := h
  intro z hz
  obtain ⟨s,hsz,lt⟩ := exists_between hz
  have pos := lt_of_le_of_lt (norm_nonneg z) hsz
  obtain ⟨B,hB⟩ := coefficientBound hs hp (rhsConverges hr) pos lt
  have sum := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) pos.le)
    ((div_lt_one pos).mpr hsz)).mul_left B
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ sum
  intro n
  rw [term,norm_mul,norm_pow]
  calc
    _ = (‖component f n‖ * s^n) * (‖z‖/s)^n := by
      unfold component
      rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hB n) (by positivity)

theorem specialize {S : Alphabet} {α : K} (ha : InDisc α) (h : IndependentAt S α) :
    AtPoint S α := atPointOfIndependent ha (fun _ => converges) h
end ArticleI
