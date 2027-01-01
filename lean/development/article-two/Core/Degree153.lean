import Core.Return151
noncomputable section
namespace II153
open II150 MvPolynomial Finset
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {j : K →+* L}

theorem bindDegree {α β : Type} (f : α → MvPolynomial β K) {B D : ℕ}
    (b : ∀ i, (f i).totalDegree ≤ B) (P : MvPolynomial α K) (deg : P.totalDegree ≤ D) :
    (bind₁ f P).totalDegree ≤ B*D := by
  rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (Nat.mul_le_mul_left B ((le_totalDegree hm).trans deg))
  rw [Finsupp.sum,mul_sum]
  apply sum_le_sum
  intro i _
  apply (totalDegree_pow ..).trans
  rw [mul_comm B]
  exact Nat.mul_le_mul_left _ (b i)

theorem ghostDegree (s : Columns l j G) (N : ℕ) (h : ∀ i, s.len i ≤ N+1) (i : Fin s.dim) :
    (ghostVar s i).totalDegree ≤ l^N := by
  let z := s.index i
  let Y := vec s (fun k => (X (some k) : TestPoly K s.dim)) z.1
  have height : z.2.val ≤ N := Nat.le_of_lt_succ (lt_of_lt_of_le z.2.isLt (h z.1))
  have small (n : ℕ) : (Y.coeff n).totalDegree ≤ 1 := by
    unfold Y vec
    rw [WittVector.coeff_mk]
    split <;> simp
  have factor (r k n : ℕ) (hk : k ≤ N) :
      ((l : TestPoly K s.dim)^r * Y.coeff n ^ (l^k)).totalDegree ≤ l^N := by
    apply (totalDegree_mul ..).trans
    rw [← map_natCast (C : K →+* TestPoly K s.dim),← map_pow,totalDegree_C,zero_add]
    apply (totalDegree_pow ..).trans
    exact (Nat.mul_le_mul_left _ (small n)).trans (by rw [mul_one]; exact Nat.pow_le_pow_right hp.out.pos hk)
  change (WittVector.ghostComponent z.2.val Y).totalDegree ≤ _
  rw [II118.formula]
  apply (totalDegree_add ..).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro k _
    exact factor k _ k ((Nat.sub_le ..).trans height)
  · simpa only [pow_zero,pow_one] using factor z.2.val 0 z.2.val (Nat.zero_le _)

theorem degreePull {m : ℕ} (s : Columns l j G) (A : Matrix (Fin m) (Fin s.dim) K)
    (N D : ℕ) (h : ∀ i, s.len i ≤ N+1) (P : TestPoly K m) (deg : P.totalDegree ≤ D) :
    (ghostPull s A P).totalDegree ≤ l^N * D := by
  apply bindDegree _ _ P deg
  intro i
  cases i with
  | none => exact (totalDegree_X _).trans_le (pow_pos hp.out.pos _)
  | some k =>
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact ghostDegree s N h i

theorem logPull {N D M : ℕ} (hN : l^N ≤ M) (hD : 2 ≤ D) :
    Real.log ((l^N*D : ℕ) : ℝ) ≤ Real.log M + Real.log D := by
  have a : (0 : ℝ) < (↑(l^N : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.out.pos _)
  have b : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_mul,Real.log_mul a.ne' b.ne']
  exact add_le_add (Real.log_le_log a (Nat.cast_le.mpr hN)) le_rfl
