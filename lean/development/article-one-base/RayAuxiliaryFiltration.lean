import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! The auxiliary polynomial construction uses a total degree bound
on the matrix variables. It is invariant under invertible linear
changes in the entries. A fixed grid replaces the coordinate box
in the doubling estimate. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

/-- An invertible shear is already enough to destroy the coordinate
box of individual degrees at most one. -/
theorem rayCoordinateDegree_shear :
    let x := (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
    let y := (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)
    let shear (i : Fin 2) := if i = 0 then x else x + y
    (∀ i, (x * y).degreeOf i ≤ 1) ∧ (bind₁ shear (x * y)).degreeOf 0 = 2 := by
  dsimp only
  constructor
  · intro i
    fin_cases i
    · simpa [degreeOf_X_of_ne] using
        (degreeOf_mul_le (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) (X 1))
    · simpa [degreeOf_X_of_ne] using
        (degreeOf_mul_le (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) (X 1))
  · simp only [map_mul, bind₁_X_right, show (1 : Fin 2) ≠ 0 by decide,
      if_false, mul_add]
    change degreeOf 0 (X 0 * X 0 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 2
    have lo : degreeOf 0 (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≤ 1 := by
      simpa [degreeOf_X_of_ne] using
        (degreeOf_mul_le (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) (X 1))
    rw [← pow_two, degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · simpa using (Nat.lt_succ_of_le lo)

/-- Substituting polynomials of total degree at most one cannot
increase total degree. This includes invertible linear substitutions
with coefficients in the original coefficient ring. -/
theorem rayLinearSubstitution_totalDegree {K Y Y' : Type} [CommSemiring K]
    (s : Y → MvPolynomial Y' K) (degree : ∀ i, (s i).totalDegree ≤ 1)
    (P : MvPolynomial Y K) : (bind₁ s P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro u mem
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun j => u j) fun j _ => ?_).trans (le_totalDegree mem)
  calc
    ((s j) ^ u j).totalDegree ≤ u j * (s j).totalDegree := totalDegree_pow _ _
    _ ≤ u j := by simpa using Nat.mul_le_mul_left (u j) (degree j)

/-- In an outer total-degree ball of radius (2md), each monomial
exponent is a grid offset plus an exponent in the ball of radius
(md). The grid has at most ((2m+1)^m) labels, independently of
the positive integer scale (d). -/
theorem rayTotalDegree_grid {Y : Type} [Fintype Y] (d : ℕ) (hd : 0 < d)
    (u : Y → ℕ) (bound : ∑ j, u j ≤ 2 * Fintype.card Y * d) :
    ∃ (label : Y → Fin (2 * Fintype.card Y + 1)) (v : Y → ℕ),
      (∀ j, u j = d * (label j).val + v j) ∧
        ∑ j, v j ≤ Fintype.card Y * d := by
  classical
  have one (j : Y) : u j ≤ 2 * Fintype.card Y * d :=
    (Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans bound
  let label (j : Y) : Fin (2 * Fintype.card Y + 1) :=
    ⟨u j / d, Nat.div_lt_iff_lt_mul hd |>.mpr
      (calc
        u j ≤ 2 * Fintype.card Y * d := one j
        _ < (2 * Fintype.card Y + 1) * d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hd)⟩
  refine ⟨label, fun j => u j % d, fun j => ?_, ?_⟩
  · exact (Nat.div_add_mod (u j) d).symm
  · calc
      ∑ j, u j % d ≤ ∑ _j : Y, d :=
        Finset.sum_le_sum fun j _ => (Nat.mod_lt (u j) hd).le
      _ = Fintype.card Y * d := by simp

/-- The grid decomposition preserves any fixed coefficient submodule.
In the Mahler application the coefficient submodule is the polynomials
in the orbit variables of total degree at most the cutoff. -/
theorem rayTotalDegree_decompose {K R Y : Type} [CommSemiring K] [CommSemiring R]
    [Module K R] [Fintype Y] [DecidableEq Y] (M : Submodule K R) (d : ℕ) (hd : 0 < d)
    (P : MvPolynomial Y R) (hP : P ∈ coeffsIn Y M)
    (bound : P.totalDegree ≤ 2 * Fintype.card Y * d) :
    ∃ Q : (Y → Fin (2 * Fintype.card Y + 1)) → MvPolynomial Y R,
      (∀ l, (Q l).totalDegree ≤ Fintype.card Y * d ∧ Q l ∈ coeffsIn Y M) ∧
        P = ∑ l, monomial (Finsupp.equivFunOnFinite.symm (fun j => d * (l j).val)) 1 * Q l := by
  classical
  have split (a : {a // a ∈ P.support}) :
      ∃ (label : Y → Fin (2 * Fintype.card Y + 1)) (v : Y → ℕ),
      (∀ j, a.val j = d * (label j).val + v j) ∧
        ∑ j, v j ≤ Fintype.card Y * d := by
    apply rayTotalDegree_grid d hd
    have le := (le_totalDegree a.property).trans bound
    rw [Finsupp.sum_fintype _ _ (by simp)] at le
    exact le
  choose label residual splitEq residualDegree using split
  let offset (l : Y → Fin (2 * Fintype.card Y + 1)) : Y →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => d * (l j).val)
  let core (a : {a // a ∈ P.support}) :=
    monomial (Finsupp.equivFunOnFinite.symm (residual a)) (P.coeff a.val)
  let Q (l : Y → Fin (2 * Fintype.card Y + 1)) :=
    ∑ a ∈ P.support.attach with label a = l, core a
  refine ⟨Q, fun l => ⟨?_, ?_⟩, ?_⟩
  · apply totalDegree_finsetSum_le
    intro a _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact residualDegree a
  · apply Submodule.sum_mem
    intro a _
    apply mem_coeffsIn.mpr
    intro e
    simp only [core, coeff_monomial]
    split_ifs
    · exact mem_coeffsIn.mp hP _
    · exact M.zero_mem
  · change P = ∑ l, monomial (offset l) 1 * Q l
    have factor (a : {a // a ∈ P.support}) :
        monomial (offset (label a)) (1 : R) * core a = monomial a.val (P.coeff a.val) := by
      have exp : offset (label a) + Finsupp.equivFunOnFinite.symm (residual a) = a.val := by
        ext j
        exact (splitEq a j).symm
      simp only [core, monomial_mul, one_mul, exp]
    calc
      P = ∑ a ∈ P.support.attach, monomial a.val (P.coeff a.val) := by
        exact P.as_sum.trans (Finset.sum_attach P.support (fun a => monomial a (P.coeff a))).symm
      _ = ∑ a ∈ P.support.attach, monomial (offset (label a)) 1 * core a :=
        Finset.sum_congr rfl fun a _ => (factor a).symm
      _ = ∑ l, monomial (offset l) 1 * Q l := by
        rw [← Finset.sum_fiberwise P.support.attach label
          (fun a => monomial (offset (label a)) 1 * core a)]
        apply Finset.sum_congr rfl
        intro l _
        simp only [Q, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]

end ArticleI.Manuscript
