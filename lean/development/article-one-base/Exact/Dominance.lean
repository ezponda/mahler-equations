import Exact.Room

/-! Explicit bounds on both sides of the comparison at the first
nonzero coefficient, uniform in every allowed choice of the scale. -/
noncomputable section
namespace ArticleI

theorem scaleUpper {M H J w : ℕ} (hm : 0 < M) (hi : H ≤ 4^M) (hw : w+M^2 ≤ J*H) :
    (w:ℝ)+(M^2:ℕ)+2 ≤ (((J:ℝ)+2)*4)^M := by
  have h : w+M^2+2 ≤ ((J+2)*4)^M := by
    have a : J+2 ≤ (J+2)^M := le_self_pow₀ (by omega) hm.ne'
    have b : 1 ≤ 4^M := Nat.one_le_pow _ _ (by decide)
    rw [mul_pow]
    apply le_trans _ (Nat.mul_le_mul_right (4^M) a)
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left J hi
    omega
  exact_mod_cast h

theorem costDominance {s : Constants} {B : ℝ} (hb : 2 ≤ B) (bound : Estimate s B)
    {z : ℂ} (lt : ‖z‖ < 1) {b : ℕ} (pos : 0 < b) (bit : B^2*‖z‖^b < 1)
    (J k c : ℕ) :
    ∃ N : ℕ, ∀ M H w : ℕ, N < M → H ≤ 4^M → w+M^2 ≤ J*H →
    ∀ u : Series, Costed s (M^2/b+c*M) k u → PowerSeries.coeff w u ≠ 0 →
    ∃ (a : ℕ) (A D : ℝ), 0 ≤ A ∧ 0 ≤ D ∧ 1 ≤ ‖component u w‖*D ∧
      (∀ i : ℕ, ‖component u i‖ ≤ A*((i:ℝ)+1)^a) ∧
      A*((w:ℝ)+(M^2:ℕ)+2)^a * ‖z‖^(M^2+1) * tailConstant z a * D < 1 := by
  have bp : 0 < B := by linarith
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (B^k) (by norm_num : (1:ℝ) < 2)
  let T := max 1 (tailConstant z a)
  have ht : 1 ≤ T := le_max_left _ _
  have tp : 0 < T := by linarith
  let Z := ((J:ℝ)+2)*4
  have zp : 0 < Z := by unfold Z;positivity
  let C := (B^c*2^a*Z^a)^2*T
  obtain ⟨N,hN⟩ := budgetRoom (norm_nonneg z) lt pos bit C (by unfold C; positivity)
  refine ⟨N,?_⟩
  intro M H w hm hi hw u h nz
  have mp : 0 < M := by omega
  let L := M^2/b
  let A := B^(L+c*M)*2^a
  let D := A*((w:ℝ)+1)^a
  have ap : 0 ≤ A := by unfold A; positivity
  have dp : 0 ≤ D := by unfold D; positivity
  have mag := growthMagnitude hb bound ha.le h
  refine ⟨a,A,D,ap,dp,(mag w).2 nz,fun i => (mag i).1,?_⟩
  let Y := B^L*(B^c*2^a*Z^a)^M
  have yp : 0 ≤ Y := by unfold Y;positivity
  have big : A*((w:ℝ)+(M^2:ℕ)+2)^a ≤ Y := by
    calc
      _ ≤ B^(L+c*M)*((2:ℝ)^a)^M*(Z^M)^a :=
        mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) mp.ne') (by positivity))
          (pow_le_pow_left₀ (by positivity) (scaleUpper mp hi hw) a)
          (by positivity) (by positivity)
      _ = Y := by
        unfold Y
        rw [pow_add,pow_mul,← pow_mul Z,mul_comm M a,pow_mul Z,mul_pow,mul_pow]
        ring
  have ds : D ≤ Y := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) (M^2))]) a) ap) big
  have ts : tailConstant z a ≤ T^M := le_trans (le_max_right _ _) (le_self_pow₀ ht mp.ne')
  apply lt_of_le_of_lt _ (hN M hm)
  calc
    _ ≤ A*((w:ℝ)+(M^2:ℕ)+2)^a*‖z‖^(M^2+1)*T^M*D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ts (by positivity)) dp
    _ ≤ Y*‖z‖^(M^2+1)*T^M*Y :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right big
        (by positivity)) (by positivity)) ds dp (by positivity)
    _ = _ := by
      change _ = (B^L)^2 * C^M * _
      unfold C Y
      rw [mul_pow _ T,← pow_mul _ 2 M,mul_comm 2 M,pow_mul]
      ring
end ArticleI
