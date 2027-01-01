import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaIndices
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open I4Base.Reduction
namespace Boxes
theorem loss (R d v : ℕ) :
    (d+R)*(M R d - M R (d-v)) ≤ v*R*M R d := by
  cases R with
  | zero => simp [M]
  | succ R =>
    have e : (d+R+1)*(d+R).choose R = M (R+1) d * (R+1) := by
      simpa [M,← Nat.add_assoc] using Nat.add_one_mul_choose_eq (d+R) R
    have b : M (R+1) d ≤ M (R+1) (d-v) + v*(d+R).choose R := by
      induction v with
      | zero => simp
      | succ v ih =>
        rw [Nat.succ_mul]
        by_cases h : v < d
        · let k := d-(v+1)
          have l := Nat.choose_le_choose R (by omega : k+R+1 ≤ d+R)
          have g : M (R+1) (d-v) = (k+R+1).choose R + M (R+1) k := by
            unfold M
            rw [show d-v+(R+1) = k+R+1+1 by omega, Nat.choose_succ_succ,
              show k+(R+1) = k+R+1 by omega]
          unfold k at g l
          omega
        · rw [show d-(v+1)=d-v by omega]
          omega
    apply (Nat.mul_le_mul_left (d+(R+1)) (Nat.sub_le_iff_le_add.mpr
      (show M (R+1) d ≤ v*(d+R).choose R + M (R+1) (d-v) by omega))).trans
    rw [← Nat.add_assoc, mul_left_comm, e]
    exact le_of_eq (by ring)

theorem ratio {A : ℝ} {u v R : ℕ} (a : 0 ≤ A) (vu : v ≤ u) :
    let d := degree A u R
    A*((M R d:ℝ)-M R (d-v)) ≤ M R d := by
  intro d
  by_cases z : u*R = 0
  · rcases Nat.mul_eq_zero.mp z with h|h
    · simp [show v=0 by omega]
    · simp [h,M]
  have p : 0 < (u:ℝ)*R := by exact_mod_cast Nat.pos_of_ne_zero z
  have b : A*u*R ≤ (d:ℝ) := Nat.le_ceil _
  have g : M R (d-v) ≤ M R d := Nat.choose_le_choose _ (by omega)
  have f : ((d:ℝ)+R)*(M R d - (M R (d-v):ℝ)) ≤ u*R*(M R d:ℝ) := by
    have h := (loss R d v).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R vu))
    exact_mod_cast (show (d+R)*(M R d-M R (d-v)) ≤ u*R*M R d from h)
  apply le_of_mul_le_mul_left _ p
  apply le_trans _ f
  rw [← mul_assoc,show (u:ℝ)*R*A=A*u*R by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α:=ℝ) R)])
    (sub_nonneg.mpr (by exact_mod_cast g))
end Boxes
end I4Dispersa
