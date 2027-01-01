import Exact.Pascal
import Exact.Rational

/-! Rationality reflects along a positive Mahler dilation. The zero
Cartier section of the polynomial denominator identity suffices. -/
namespace ArticleI.Manuscript

open PowerSeries
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4200000

private noncomputable def rayZeroSection (q : ℕ) (f : Series) : Series :=
  PowerSeries.mk (fun n => PowerSeries.coeff (q*n) f)

private theorem rayZeroSection_mul (q : ℕ) (pos : 0 < q) (f g : Series) :
    rayZeroSection q (f * V q g) = rayZeroSection q f * g := by
  classical
  apply PowerSeries.ext
  intro n
  rw [rayZeroSection, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let s := (Finset.antidiagonal (q*n)).filter (fun ij => q ∣ ij.2)
  have cut : (∑ p ∈ s, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (V q g)) =
      ∑ p ∈ Finset.antidiagonal (q*n), PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (V q g) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ij h notIn
    have no : ¬ q ∣ ij.2 := fun dvd => notIn (Finset.mem_filter.mpr ⟨h,dvd⟩)
    rw [V, PowerSeries.coeff_mk, if_neg no, mul_zero]
  rw [← cut]
  symm
  apply Finset.sum_bij (fun ij _ => (q*ij.1,q*ij.2))
  · intro ij ijMem
    refine Finset.mem_filter.mpr ⟨?_, dvd_mul_right _ _⟩
    rw [Finset.mem_antidiagonal, ← Nat.mul_add, Finset.mem_antidiagonal.mp ijMem]
  · intro a _ b _ eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left pos (congrArg Prod.fst eq))
      (Nat.eq_of_mul_eq_mul_left pos (congrArg Prod.snd eq))
  · rintro ⟨a,b⟩ h
    have ⟨inSum,dvd⟩ := Finset.mem_filter.mp h
    have sum := Finset.mem_antidiagonal.mp inSum
    obtain ⟨b,rfl⟩ := dvd
    have asize : a = q*(n-b) := by
      have bsize : b ≤ n := Nat.le_of_mul_le_mul_left (by omega : q*b ≤ q*n) pos
      rw [Nat.mul_sub_left_distrib]
      omega
    have bsize : b ≤ n := Nat.le_of_mul_le_mul_left (by omega : q*b ≤ q*n) pos
    refine ⟨(n-b,b), Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel bsize), ?_⟩
    exact Prod.ext asize.symm rfl
  · intro ij _
    simp [rayZeroSection, V, Nat.mul_div_cancel_left _ pos]

private noncomputable def rayZeroSectionPolynomial (q : ℕ) (P : Polynomial K) : Polynomial K :=
  ∑ j ∈ Finset.range (P.natDegree+1), Polynomial.monomial j (P.coeff (q*j))

private theorem rayZeroSectionPolynomial_coeff (q : ℕ) (pos : 0 < q) (P : Polynomial K) (j : ℕ) :
    (rayZeroSectionPolynomial q P).coeff j = P.coeff (q*j) := by
  classical
  rw [rayZeroSectionPolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Polynomial.coeff_monomial, ne, ne]
  · intro no
    have beyond : P.natDegree < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using no
    have bigger : j ≤ q*j := by nlinarith
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (beyond.trans_le bigger), map_zero, Polynomial.coeff_zero]

private theorem rayZeroSectionPolynomial_coe (q : ℕ) (pos : 0 < q) (P : Polynomial K) :
    (rayZeroSectionPolynomial q P : Series) = rayZeroSection q (P : Series) := by
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, rayZeroSectionPolynomial_coeff q pos, rayZeroSection, PowerSeries.coeff_mk,
    Polynomial.coeff_coe]

theorem rayRationalReflection (q : ℕ) (pos : 0 < q) (f : Series)
    (h : V q f ∈ rational) : f ∈ rational := by
  obtain ⟨N,D,d0,eq⟩ := h
  have pulled := congrArg (rayZeroSection q) eq
  rw [rayZeroSection_mul q pos, ← rayZeroSectionPolynomial_coe q pos,
    ← rayZeroSectionPolynomial_coe q pos] at pulled
  refine ⟨rayZeroSectionPolynomial q N, rayZeroSectionPolynomial q D, ?_, pulled⟩
  rwa [← Polynomial.coeff_zero_eq_eval_zero, rayZeroSectionPolynomial_coeff q pos, Nat.mul_zero, Polynomial.coeff_zero_eq_eval_zero]

end ArticleI.Manuscript
