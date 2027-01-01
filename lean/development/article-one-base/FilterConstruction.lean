import PeriodicFibres
import Mathlib.LinearAlgebra.Vandermonde

/-! Explicit bounded filter with a prescribed order of vanishing. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

def filterPolynomial (orders : Finset ℕ) : Polynomial ℤ :=
  ∏ e ∈ orders, (1 - X^e)

theorem filterProperties (orders : Finset ℕ) (positive : ∀ e ∈ orders, 0 < e) :
    (filterPolynomial orders).coeff 0 = 1 ∧
    (X-1)^orders.card ∣ filterPolynomial orders ∧
    (filterPolynomial orders).natDegree ≤ ∑ e ∈ orders, e := by
  refine ⟨?_,?_,?_⟩
  · rw [filterPolynomial,Polynomial.coeff_zero_prod]
    apply prod_eq_one
    intro e he
    simp [Ne.symm (Nat.ne_of_gt (positive e he))]
  · rw [filterPolynomial,← Finset.prod_const (X-1)]
    apply prod_dvd_prod_of_dvd
    intro e he
    have div : X-1 ∣ (X:Polynomial ℤ)^e-1 := by simpa using sub_dvd_pow_sub_pow (X : Polynomial ℤ) 1 e
    convert dvd_neg.mpr div using 1 <;> ring
  · rw [filterPolynomial]
    refine (Polynomial.natDegree_prod_le orders _).trans ?_
    apply sum_le_sum
    intro e he
    exact (Polynomial.natDegree_sub_le 1 (X^e)).trans (by simp)
end ArticleI.Manuscript

namespace ArticleI.Manuscript
open Finset Matrix
open scoped Classical

/-- The selected positive degrees form an arithmetic progression in
one CRT residue class. Their moment matrix is nonsingular over ℚ. -/
theorem residueVandermonde (count residue modulus : ℕ) (positive : 0 < modulus) :
    let degrees : Fin count → ℚ := fun i => (residue + modulus * (i.val+1) : ℕ)
    Function.Injective degrees ∧ (Matrix.vandermonde degrees).det ≠ 0 := by
  dsimp only
  have inj : Function.Injective (fun i : Fin count => ((residue + modulus * (i.val+1) : ℕ) : ℚ)) := by
    intro i j h
    apply Fin.ext
    have hh : ((residue + modulus * (i.val+1) : ℕ) : ℚ) = ((residue + modulus * (j.val+1) : ℕ) : ℚ) := h
    have e : residue + modulus*(i.val+1) = residue + modulus*(j.val+1) := by exact_mod_cast hh
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel e))
  exact ⟨inj,Matrix.det_vandermonde_ne_zero_iff.mpr inj⟩
end ArticleI.Manuscript

namespace ArticleI.Manuscript
open Finset Matrix
open scoped Classical

theorem residueMoments (count residue modulus : ℕ) (positive : 0 < modulus) :
    ∃ c : Fin count → ℚ, ∀ k : Fin count,
      ∑ i : Fin count, c i * ((residue + modulus*(i.val+1) : ℕ) : ℚ)^k.val =
        if k.val = 0 then -1 else 0 := by
  let d : Fin count → ℚ := fun i => (residue + modulus*(i.val+1) : ℕ)
  let A := (Matrix.vandermonde d).transpose
  have nonsing : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact (residueVandermonde count residue modulus positive).2
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr nonsing)
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_of_invertible A
    (fun k : Fin count => if k.val = 0 then -1 else 0)
  refine ⟨c,fun k => ?_⟩
  have t := congrFun hc k
  simpa [A,d,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,mul_comm] using t
end ArticleI.Manuscript

namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

theorem residueIntegerMoments (count residue modulus : ℕ) (positive : 0 < modulus) :
    ∃ (M : ℕ) (c : Fin count → ℤ), 0 < M ∧ ∀ k : Fin count,
      ∑ i : Fin count, (c i : ℚ) * ((residue + modulus*(i.val+1) : ℕ) : ℚ)^k.val =
        if k.val = 0 then -(M : ℚ) else 0 := by
  obtain ⟨q,hq⟩ := residueMoments count residue modulus positive
  let M := ∏ i : Fin count, (q i).den
  have pos : 0 < M := prod_pos fun i _ => (q i).den_pos
  have div (i : Fin count) : (q i).den ∣ M := dvd_prod_of_mem _ (mem_univ i)
  let c (i : Fin count) : ℤ := ((M / (q i).den : ℕ) : ℤ) * (q i).num
  refine ⟨M,c,pos,fun k => ?_⟩
  have eq (i : Fin count) : (c i : ℚ) = (M : ℚ) * q i := by
    have d := (q i).den_mul_eq_num
    have e : ((M / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = M := by
      exact_mod_cast Nat.div_mul_cancel (div i)
    simp only [c,Int.cast_mul,Int.cast_natCast,← d,← mul_assoc,e]
  simp_rw [eq]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [hq k]
  split <;> ring
end ArticleI.Manuscript

namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

/-- Integer coefficients of the moment filter in a fixed residue class. -/
def momentFilter (count residue modulus M : ℕ) (c : Fin count → ℤ) : Polynomial ℤ :=
  C (M : ℤ) + ∑ i : Fin count, monomial (residue + modulus*(i.val+1)) (c i)

theorem momentFilter_support (count residue modulus M : ℕ) (positive : 0 < modulus)
    (c : Fin count → ℤ) :
    (momentFilter count residue modulus M c).coeff 0 = M ∧
    ∀ n ∈ (momentFilter count residue modulus M c).support, n ≠ 0 →
      n % modulus = residue % modulus := by
  have degpos (i : Fin count) : 0 < residue + modulus*(i.val+1) := by positivity
  constructor
  · simp [momentFilter,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial, Nat.ne_of_gt positive]
  · intro n hn nz
    by_contra h
    have no (i : Fin count) : n ≠ residue + modulus*(i.val+1) := by
      intro eq
      apply h
      rw [eq,Nat.add_mod,Nat.mul_mod]
      simp
    have := Polynomial.mem_support_iff.mp hn
    apply this
    simp [momentFilter,Polynomial.finsetSum_coeff,nz,Polynomial.coeff_monomial,fun i => Ne.symm (no i)]
end ArticleI.Manuscript
