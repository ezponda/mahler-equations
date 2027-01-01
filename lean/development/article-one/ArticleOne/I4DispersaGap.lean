import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaSize
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

open I4Base.Reduction
variable {H m D : ℕ} [NeZero m] {α : K} {C : ℝ}

theorem realGap {N n e A H C h ε : ℝ} (p : 0 < N) (q : 0 ≤ n) (l : n ≤ N)
    (r : A*(N-n) ≤ N) (a : 0 < A) (b : 0 < H) (c : 0 ≤ C) (k : 0 ≤ e)
    (g : 2*e*(C+2) < ε*A) (hh : h ≤ H/A) :
    e*N*(C*H+H/A) < N*H*ε/2 + e*n*(C*H-h) := by
  have x : (N-n)*(C*H) ≤ N*(H/A)*C := by
    have r' := (le_div_iff₀ a).mpr (show (N-n)*A ≤ N by rwa [mul_comm])
    apply (mul_le_mul_of_nonneg_right r' (mul_nonneg c b.le)).trans
    exact le_of_eq (by ring)
  have y := (mul_le_mul_of_nonneg_left hh q).trans
    (mul_le_mul_of_nonneg_right l (div_nonneg b.le a.le))
  have z : e*(C+2)*(H/A)*N < N*H*ε/2 := by
    have f : 2*e*(C+2)/A < ε := (div_lt_iff₀ a).mpr g
    rw [div_eq_mul_inv] at f ⊢
    linarith only [mul_lt_mul_of_pos_right f (mul_pos b p)]
  linarith only [z,mul_le_mul_of_nonneg_left x k,mul_le_mul_of_nonneg_left y k]

theorem gap {A ε h C₂ : ℝ} {u v e : ℕ} (a : 0 < A) (ep : 0 < ε) (cp : 0 ≤ C₂)
    (g : 4*e*(C₂+1)/ε < A) (hh : h ≤ H/A) (vu : v ≤ u) (mh : m ≤ H) (R : ℕ) :
    let d := degree A u R
    ((e*M R d:ℕ):ℝ)*(C₂*H+H/A) <
      ((M R d*(H/m):ℕ):ℝ)*(ε*m) + ((e*M R (d-v):ℕ):ℝ)*(C₂*H-h) := by
  intro d
  simp only [Nat.cast_mul]
  have p : 0 < M R d := Nat.choose_pos (by omega)
  have q : M R (d-v) ≤ M R d := Nat.choose_le_choose _ (by omega)
  have k := (div_lt_iff₀ ep).mp g
  apply lt_of_lt_of_le (realGap (ε:=ε) (by exact_mod_cast p : (0:ℝ) < M R d)
    (Nat.cast_nonneg (M R (d-v))) (by exact_mod_cast q) (ratio a.le vu) a
    (by exact_mod_cast (NeZero.pos m).trans_le mh : (0:ℝ)<H) cp (Nat.cast_nonneg e)
    (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) cp]) hh)
  apply add_le_add_left
  have b : (H:ℝ) ≤ 2*m*((H/m:ℕ):ℝ) := by exact_mod_cast shifts mh
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (Nat.cast_nonneg (M R d)) ep.le)]
end Boxes
end I4Dispersa
