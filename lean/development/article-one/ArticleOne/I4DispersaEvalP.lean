import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaHeights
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

def evalP (r : Fin R → ZMod m) (D : ℕ) (α : K) :
    (Idx R d H m → ℤ) →+ MvPolynomial (Fin R) K where
  toFun x := ∑ i, monomial (expo i) ((D:K)^H * α^(time r i) * (x i:K))
  map_zero' := by simp
  map_add' x y := by simp [mul_add,map_add,sum_add_distrib]

theorem evalP_eq (r : Fin R → ZMod m) (x : Idx R d H m → ℤ) :
    evalP r D α x = MvPolynomial.C ((D:K)^H) *
      ∑ i, monomial (expo i) (α^(time r i) * (x i:K)) := by
  rw [mul_sum]
  simp only [evalP,AddMonoidHom.coe_mk,ZeroHom.coe_mk,C_mul_monomial,mul_assoc]

theorem evalHouse (r : Fin R → ZMod m) (dp : 0 < D) (dc : (D:ℝ) ≤ C)
    (a : Sized ((D:K)*α) C) {L : ℝ}
    {x : Idx R d H m → ℤ} (hx : x ∈ cube _ 0 ⌊exp L⌋) :
    (evalP r D α x).totalDegree ≤ d ∧
    PolyHouse (evalP r D α x) (H*log C+L+log ((M R d:ℝ)*(H/m:ℕ)+1)) := by
  have cp := lt_of_lt_of_le (Nat.cast_pos.mpr dp) dc
  change (∑ i, monomial (expo i) ((D:K)^H * α^(time r i) * (x i:K))).totalDegree ≤ d ∧ _
  constructor
  · apply degreeSum
    intro i _
    exact (totalDegree_monomial_le _ _).trans i.1.property
  intro t
  simp only [evalP,AddMonoidHom.coe_mk,ZeroHom.coe_mk,coeff_sum]
  apply IntegralHouse.sum
  · intro i _
    rw [coeff_monomial]
    split
    · have h := (admissible r i).1
      have b := ((sizedNat (K:=K) D dc).pow (H-time r i)).mul (a.pow (time r i))
      rw [mul_pow,← mul_assoc,← pow_add,← pow_add,Nat.sub_add_cancel h] at b
      obtain ⟨z,e,hz⟩ := b
      have f : IntegralHouse ((D:K)^H * α^(time r i)) (H*log C) :=
        ⟨z,e.symm,by rw [Real.exp_nat_mul,Real.exp_log cp]; exact hz⟩
      obtain ⟨l,u⟩ := memCube.mp hx i
      apply f.mul
      apply integer
      rw [abs_of_nonneg (by exact_mod_cast l : (0:ℝ) ≤ x i)]
      exact Int.le_floor.mp u
    · exact IntegralHouse.zero _
  · rw [Real.exp_log (by positivity),card_univ,cardIdx,Nat.cast_mul]
    simp
end Boxes
end I4Dispersa
