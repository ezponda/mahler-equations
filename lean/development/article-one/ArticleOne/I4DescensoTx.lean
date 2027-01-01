import ArticleOne.I4DescensoRegroup
import Mathlib.Algebra.MvPolynomial.Eval
namespace I4Descenso
open Finset PowerSeries
noncomputable section
variable {I : Type} {N : ℕ}

abbrev MP (I : Type) := MvPolynomial I ℚ

def liftSeries (I : Type) := PowerSeries.map (MvPolynomial.C : ℚ →+* MP I)

def Tx (x : ℕ) (jp : PS) (plus : I → PS) (P : MP I) : MP I :=
  coeff x (liftSeries I jp * MvPolynomial.eval₂
    (PowerSeries.C.comp (MvPolynomial.C : ℚ →+* MP I))
    (fun i => liftSeries I (plus i) + C (MvPolynomial.X i)) P)

theorem liftCoeff (x : ℕ) (s : PS) (a : MP I) :
    coeff x (liftSeries I s * C a) = MvPolynomial.C (coeff x s) * a := by
  rw [coeff_mul_C,liftSeries,coeff_map]

def word (s : Slots N) (v : Fin N → I) : MP I := ∏ k ∈ s, MvPolynomial.X (v k)

theorem txWord (s : Slots N) (v : Fin N → I) (x : ℕ) (jp : PS) (plus Y : I → PS) :
    MvPolynomial.aeval Y (Tx x jp plus (word s v)) =
      translate s x jp (plus ∘ v) (Y ∘ v) := by
  let f := PowerSeries.C.comp (MvPolynomial.C : ℚ →+* MP I)
  let g := fun i => liftSeries I (plus i) + C (MvPolynomial.X i)
  change MvPolynomial.aeval Y (coeff x (liftSeries I jp * MvPolynomial.eval₂Hom f g (word s v))) = _
  rw [word,map_prod]
  simp only [MvPolynomial.eval₂Hom_X',g]
  rw [prod_add,mul_sum,map_sum,map_sum,translate]
  refine sum_congr rfl fun t _ => ?_
  rw [← map_prod,← map_prod,← mul_assoc,← map_mul,liftCoeff,map_mul,map_prod]
  simp only [MvPolynomial.aeval_C,MvPolynomial.aeval_X,Function.comp_apply,Algebra.smul_def]

theorem txSum {J : Type} (s : Finset J) (c : J → ℚ) (P : J → MP I)
    (x : ℕ) (jp : PS) (plus : I → PS) :
    Tx x jp plus (∑ j ∈ s, c j • P j) = ∑ j ∈ s, c j • Tx x jp plus (P j) := by
  let f := PowerSeries.C.comp (MvPolynomial.C : ℚ →+* MP I)
  let g := fun i => liftSeries I (plus i) + C (MvPolynomial.X i)
  change coeff x (liftSeries I jp * MvPolynomial.eval₂Hom f g _) = _
  rw [map_sum,mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.smul_eq_C_mul,map_mul (MvPolynomial.eval₂Hom f g),MvPolynomial.eval₂Hom_C]
  rw [RingHom.comp_apply, mul_left_comm,coeff_C_mul,MvPolynomial.smul_eq_C_mul]
  rfl
end
end I4Descenso
