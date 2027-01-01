import Exact.FixedConstants
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Regular rational power series, including cancellation of a
nonzero multiplier which may vanish at the origin. -/
noncomputable section
namespace ArticleI
open Polynomial
variable {u v : Series}

theorem rationalProduct (a : u ∈ rational) (b : v ∈ rational) : u*v ∈ rational := by
  obtain ⟨N,D,h,e⟩ := a
  obtain ⟨A,B,k,f⟩ := b
  refine ⟨N*A,D*B,by rw [eval_mul];exact mul_ne_zero h k,?_⟩
  rw [coe_mul,coe_mul,← e,← f]
  ring

theorem polyRational (D : K[X]) : (D : Series) ∈ rational :=
  ⟨D,1,by simp [Represents]⟩

theorem fractionRegular {N D : K[X]} (nd : D ≠ 0) (e : (D:Series)*v = (N:Series)) :
    v ∈ rational := by
  have split : ∃ G A B : K[X], N = G*A ∧ D = G*B ∧ IsCoprime A B := by
    obtain ⟨A,B,t,w,c⟩ := extract_gcd N D
    exact ⟨_,A,B,t,w,(gcd_isUnit_iff_isRelPrime.mp c).isCoprime⟩
  obtain ⟨G,A,B,t,w,cop⟩ := split
  have ng : (G:Series) ≠ 0 := by
    rw [Ne,coe_eq_zero_iff]
    exact left_ne_zero_of_mul (show G*B ≠ 0 by rw [← w];exact nd)
  have f : (B:Series)*v = (A:Series) := by
    apply mul_left_cancel₀ ng
    rw [t,w,coe_mul,coe_mul,mul_assoc] at e
    exact e
  refine ⟨A,B,?_,f⟩
  intro z
  have h := congrArg PowerSeries.constantCoeff f
  rw [map_mul,constantCoeff_coe,constantCoeff_coe,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at h
  have zero : A.eval 0 = 0 := by
    rw [← h,z,zero_mul]
  obtain ⟨s,t,b⟩ := cop
  have y := congrArg (eval (0:K)) b
  simp [zero,z] at y

theorem rationalCancel (a : u ∈ rational) (nz : u ≠ 0) (b : u*v ∈ rational) : v ∈ rational := by
  obtain ⟨N,D,h,e⟩ := a
  obtain ⟨A,B,k,f⟩ := b
  have nd : D ≠ 0 := by intro z;simp [z] at h
  have nb : B ≠ 0 := by intro z;simp [z] at k
  have nn : N ≠ 0 := by
    rw [Ne,← coe_eq_zero_iff,← e]
    exact mul_ne_zero (by rwa [Ne,coe_eq_zero_iff]) nz
  apply fractionRegular (N:=D*A) (mul_ne_zero nb nn)
  rw [coe_mul,coe_mul,← e,← f]
  ring

end ArticleI
