import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic
import RayAuxiliaryTruncation

/-! Move the orbit variables into the coefficient ring without
altering any of the double coefficients. The truncation output
then has the orientation used by the rational coefficient matrix. -/

namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false

theorem rayAuxiliaryFlip_coefficient {K Y Z : Type} [CommSemiring K]
    (P : MvPolynomial Z (MvPolynomial Y K)) (a : Z →₀ ℕ) (b : Y →₀ ℕ) :
    ((commAlgEquiv K Z Y P).coeff b).coeff a = (P.coeff a).coeff b := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial u Pu =>
    induction Pu using MvPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial v c =>
      have flip : commAlgEquiv K Z Y (monomial u (monomial v c)) = monomial v (monomial u c) :=
        AddMonoidAlgebra.commAlgEquiv_single_single (R := K) u v c
      rw [flip]
      simp only [coeff_monomial]
      split_ifs <;> simp_all

theorem rayAuxiliaryFlip_degree {K Y Z : Type} [CommSemiring K]
    (P : MvPolynomial Z (MvPolynomial Y K)) (D H : ℕ)
    (orbit : P.totalDegree ≤ H) (matrix : ∀ a, (P.coeff a).totalDegree ≤ D) :
    (commAlgEquiv K Z Y P).totalDegree ≤ D ∧
      ∀ b, ((commAlgEquiv K Z Y P).coeff b).totalDegree ≤ H := by
  let Q := commAlgEquiv K Z Y P
  change Q.totalDegree ≤ D ∧ ∀ b, (Q.coeff b).totalDegree ≤ H
  constructor
  · rw [totalDegree, Finset.sup_le_iff]
    intro b hb
    have nonzero : Q.coeff b ≠ 0 := mem_support_iff.mp hb
    have witness : ∃ a : Z →₀ ℕ, (Q.coeff b).coeff a ≠ 0 := by
      by_contra! h
      apply nonzero
      ext a
      simpa using h a
    obtain ⟨a, ha⟩ := witness
    have cross : (P.coeff a).coeff b ≠ 0 := by
      rwa [← rayAuxiliaryFlip_coefficient]
    exact (le_totalDegree (mem_support_iff.mpr cross)).trans (matrix a)
  · intro b
    rw [totalDegree, Finset.sup_le_iff]
    intro a ha
    have cross : (P.coeff a).coeff b ≠ 0 :=
      (rayAuxiliaryFlip_coefficient P a b) ▸ mem_support_iff.mp ha
    have ha' : P.coeff a ≠ 0 := fun h => cross (by simp [h])
    exact (le_totalDegree (mem_support_iff.mpr ha')).trans orbit

/-- The actual truncated expression fits the bounded coefficient
orientation used by the relation quotient, at the same two cutoffs. -/
theorem rayTruncatedAuxiliary_flip_degree {K Y Z : Type} [CommRing K] [Fintype Z] [DecidableEq Z]
    {d : ℕ} (p D : ℕ) (hp : 0 < p) (F : MvPowerSeries Z (MvPolynomial Y K))
    (linear : ∀ a, (MvPowerSeries.coeff a F).totalDegree ≤ 1)
    (P : Fin (d + 1) → MvPowerSeries Z (MvPolynomial Y K))
    (degree : ∀ j a, (MvPowerSeries.coeff a (P j)).totalDegree ≤ D) :
    let Q := commAlgEquiv K Z Y (rayAuxiliaryTruncate p F P)
    Q.totalDegree ≤ D + d ∧ ∀ b, (Q.coeff b).totalDegree ≤ p - 1 := by
  obtain ⟨outer, inner⟩ := rayAuxiliaryTruncate_degree p D hp F linear P degree
  exact rayAuxiliaryFlip_degree _ _ _ (by omega) inner

abbrev RayAuxiliaryExponent (Y : Type) (D : ℕ) :=
  {u : Y →₀ ℕ // u.sum (fun _ e => e) ≤ D}

theorem rayAuxiliaryExponent_finite (Y : Type) [Fintype Y] [DecidableEq Y] (D : ℕ) :
    Finite (RayAuxiliaryExponent Y D) := by
  let encode (u : RayAuxiliaryExponent Y D) (i : Y) : Fin (D + 1) :=
    ⟨u.val i, Nat.lt_succ_of_le (by
      have degree := u.property
      rw [Finsupp.sum_fintype _ _ (by simp)] at degree
      exact (Finset.single_le_sum (f := u.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans degree)⟩
  apply Finite.of_injective encode
  intro u v eq
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  exact congrArg Fin.val (congrFun eq i)

theorem rayAuxiliaryCoefficient_eq {K Y Z : Type} [CommSemiring K] [Fintype Y] [DecidableEq Y]
    (P : MvPolynomial Y (MvPolynomial Z K)) (D : ℕ) (degree : P.totalDegree ≤ D) :
    letI : Fintype (RayAuxiliaryExponent Y D) := @Fintype.ofFinite _ (rayAuxiliaryExponent_finite Y D)
    P = ∑ a : RayAuxiliaryExponent Y D, monomial a.val (P.coeff a.val) := by
  let _ : Finite (RayAuxiliaryExponent Y D) := rayAuxiliaryExponent_finite Y D
  classical
  let _ : Fintype (RayAuxiliaryExponent Y D) := Fintype.ofFinite _
  ext b
  rw [coeff_sum]
  by_cases hb : b.sum (fun _ e => e) ≤ D
  · let a : RayAuxiliaryExponent Y D := ⟨b, hb⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro a' _ ne
      have diff : a'.val ≠ b := fun he => ne (Subtype.ext he)
      simp [coeff_monomial, diff]
    · simp
  · have zero : P.coeff b = 0 := by
      by_contra nz
      exact hb ((le_totalDegree (mem_support_iff.mpr nz)).trans degree)
    rw [zero, Finset.sum_eq_zero]
    intro a _
    have diff : a.val ≠ b := by
      intro eq
      exact hb (eq ▸ a.property)
    simp [coeff_monomial, diff]

end ArticleI.Manuscript
