import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaEvalP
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

abbrev dim (K : Type) [Field K] [NumberField K] := Fintype.card (I4Contacto.IB K)

theorem low (L : ℝ) (n : ℕ) :
    exp (n*L) ≤ (((⌊exp L⌋+1-0:Int).toNat^n:ℕ):ℝ) := by
  rw [Real.exp_nat_mul,Nat.cast_pow]
  apply pow_le_pow_left₀ (exp_pos _).le
  have p := Int.floor_nonneg.mpr (exp_pos L).le
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.lt_floor_add_one (exp L)]

theorem high (x : ℝ) (p : 0 ≤ x) (O : ℝ) (b : 2*x+1 ≤ exp O) (n : ℕ) :
    (((⌊x⌋+1- -⌊x⌋:Int).toNat^n:ℕ):ℝ) ≤ exp (n*O) := by
  rw [Real.exp_nat_mul,Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  have f := Int.floor_nonneg.mpr p
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le x]

theorem size (K : Type) [Field K] [NumberField K] (R d H m v : ℕ) (X Y O z : ℝ)
    (p : 0 ≤ z) (b : 2*z+1 ≤ exp O)
    (g : ((dim K*M R d:ℕ):ℝ)*O <
      ((M R d*(H/m):ℕ):ℝ)*X + ((dim K*M R (d-v):ℕ):ℝ)*Y) :
    (lattice K R d (-⌊z⌋) ⌊z⌋).card <
      ((cube (Idx R d H m) 0 ⌊exp X⌋) ×ˢ (lattice K R (d-v) 0 ⌊exp Y⌋)).card := by
  rw [card_product,cardCube,cardIdx,cardLattice,cardLattice]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply lt_of_le_of_lt (high _ p _ b _)
  apply lt_of_lt_of_le (Real.exp_lt_exp.mpr g)
  rw [Real.exp_add]
  exact mul_le_mul (low X _) (low Y _) (exp_pos _).le (by positivity)
end Boxes
end I4Dispersa
