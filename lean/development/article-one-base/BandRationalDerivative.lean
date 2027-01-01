import BandDifferential
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Degree bounds for the differential argument in the factor field. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

variable {S F : Type} [Fintype S] [Field F] [Algebra K F]

/-- Partial differentiation does not increase total degree. -/
theorem bandPDerivDegree (p : S) (P : MvPolynomial S K) :
    (pderiv p P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have size : (a-Finsupp.single p 1).sum (fun _ n => n) ≤ a.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Finsupp.sum_fintype a _ (fun _ => rfl)]
    apply sum_le_sum
    intro q _
    rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  exact size.trans (le_sup (f := fun b => b.sum (fun _ n => n)) ha)

/-- Chain rule in the actual field in which the operator variables are
evaluated. -/
theorem bandAEvalDerivation (x : S → F) (D : Derivation K F F) (P : MvPolynomial S K) :
    D (aeval x P) = ∑ p, aeval x (pderiv p P) * D (x p) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C k => simp
  | add P Q hp hq => simp [map_add,hp,hq,add_mul,sum_add_distrib]
  | mul_X P j hp =>
    rw [map_mul,aeval_X,D.leibniz,smul_eq_mul,smul_eq_mul,hp]
    simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,sum_add_distrib]
    have first : (∑ p, aeval x (pderiv p P) * x j * D (x p)) =
        x j * ∑ p, aeval x (pderiv p P) * D (x p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    have second : (∑ p, aeval x P * aeval x (pderiv p (X j : MvPolynomial S K)) * D (x p)) =
        aeval x P * D (x j) := by
      rw [sum_eq_single j]
      · simp
      · intro p _ h
        simp [pderiv_X_of_ne (Ne.symm h)]
      · simp
    rw [first,second,add_comm]

/-- Rational complexity in the coordinate algebra of the quotient. -/
def BandRationalDegree (x : S → F) (H : ℕ) (y : F) : Prop :=
  ∃ P Q : MvPolynomial S K, P.totalDegree ≤ H ∧ Q.totalDegree ≤ H ∧
    aeval x Q ≠ 0 ∧ y = aeval x P / aeval x Q

set_option maxHeartbeats 1500000 in
/-- A fixed denominator for the derivatives of the coordinates gives
linear degree growth for differentiation of every rational element. -/
theorem bandRationalDerivativeDegree (x : S → F) (D : Derivation K F F)
    (B : MvPolynomial S K) (N : S → MvPolynomial S K) (C : ℕ)
    (nonzero : aeval x B ≠ 0) (degB : B.totalDegree ≤ C)
    (degN : ∀ p, (N p).totalDegree ≤ C)
    (coordinates : ∀ p, D (x p) = aeval x (N p) / aeval x B)
    (H : ℕ) (y : F) (size : BandRationalDegree x H y) :
    BandRationalDegree x (2*H+C) (D y) := by
  obtain ⟨P,Q,dp,dq,qn,hy⟩ := size
  let derivativeNumerator (P : MvPolynomial S K) := ∑ p, pderiv p P * N p
  have derivative (P : MvPolynomial S K) :
      D (aeval x P) = aeval x (derivativeNumerator P) / aeval x B := by
    rw [bandAEvalDerivation]
    simp_rw [coordinates,← mul_div_assoc,← sum_div,derivativeNumerator,map_sum,map_mul]
  have deg (P : MvPolynomial S K) : (derivativeNumerator P).totalDegree ≤ P.totalDegree+C := by
    apply totalDegree_finsetSum_le
    exact fun p _ => (totalDegree_mul _ _).trans (Nat.add_le_add (bandPDerivDegree p P) (degN p))
  refine ⟨derivativeNumerator P * Q - P * derivativeNumerator Q,B*(Q*Q),?_,?_,?_,?_⟩
  · rw [sub_eq_add_neg]
    apply (totalDegree_add _ _).trans
    apply max_le
    · have h := (totalDegree_mul _ _).trans (Nat.add_le_add ((deg P).trans
        (Nat.add_le_add_right dp C)) dq)
      omega
    · rw [totalDegree_neg]
      have h := (totalDegree_mul _ _).trans (Nat.add_le_add dp ((deg Q).trans
        (Nat.add_le_add_right dq C)))
      omega
  · have h := (totalDegree_mul B (Q*Q)).trans (Nat.add_le_add degB
      ((totalDegree_mul Q Q).trans (Nat.add_le_add dq dq)))
    omega
  · simp [nonzero,qn]
  · rw [hy,D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,derivative,derivative]
    simp only [map_sub,map_mul]
    field_simp [qn,nonzero]

/-- Clear a finite list of coordinate derivatives by a single denominator.
The degree constant then depends only on the chosen derivation and the
coordinate presentation. -/
theorem derivativeDegreeOfRationalCoordinates (x : S → F) (D : Derivation K F F)
    (represent : ∀ p : S, ∃ P Q : MvPolynomial S K, aeval x Q ≠ 0 ∧
      D (x p) = aeval x P / aeval x Q) :
    ∃ C : ℕ, ∀ H y, BandRationalDegree x H y → BandRationalDegree x (2*H+C) (D y) := by
  classical
  choose P Q noneq read using represent
  let B := ∏ p, Q p
  let N (p : S) := (∏ j ∈ univ.erase p, Q j)*P p
  let C := max B.totalDegree (univ.sup fun p => (N p).totalDegree)
  have bn : aeval x B ≠ 0 := by
    rw [show B = ∏ p, Q p from rfl,map_prod]
    exact prod_ne_zero_iff.mpr (fun p _ => noneq p)
  have formula (p : S) : D (x p) = aeval x (N p) / aeval x B := by
    let R := ∏ j ∈ univ.erase p, Q j
    have d : B = R*Q p := (prod_erase_mul univ Q (mem_univ p)).symm
    have rn : aeval x R ≠ 0 := by
      rw [show R = ∏ j ∈ univ.erase p, Q j from rfl,map_prod]
      exact prod_ne_zero_iff.mpr (fun j _ => noneq j)
    rw [read,d,show N p = R*P p from rfl,map_mul,map_mul]
    field_simp [rn,noneq p]
  exact ⟨C,fun H y h => bandRationalDerivativeDegree x D B N C bn (le_max_left _ _)
    (fun p => (le_sup (f := fun p => (N p).totalDegree) (mem_univ p)).trans (le_max_right _ _))
    formula H y h⟩

end ArticleI.Manuscript
