import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight

/-! A finite-variable polynomial in characteristic zero with
constant partial derivatives has total degree at most one. -/
namespace ArticleI.Manuscript

open MvPolynomial Finsupp

set_option autoImplicit false

theorem rayPolynomialTotalDegree_of_constantPartials {I K : Type} [Field K] [CharZero K]
    (P : MvPolynomial I K) (constant : ∀ i, ∃ c : K, pderiv i P = C c) :
    P.totalDegree ≤ 1 := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro a ha
  by_contra! large
  have an : a ≠ 0 := by intro h; simp [h] at large
  have occupied : a.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (by intro h; exact an (Finsupp.support_eq_empty.mp h))
  obtain ⟨i, hi⟩ := occupied
  let u := a - single i 1
  have add : u + single i 1 = a :=
    tsub_add_cancel_of_le (single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
  have un : u ≠ 0 := by
    intro eq
    rw [eq, zero_add] at add
    have impossible := congrArg Finsupp.degree add
    rw [Finsupp.degree_single] at impossible
    exact (Nat.ne_of_lt large) impossible
  obtain ⟨c, formula⟩ := constant i
  have reads := congrArg (fun Q : MvPolynomial I K => Q.coeff u) formula
  rw [coeff_pderiv, coeff_C, if_neg (Ne.symm un), add] at reads
  have nz : (↑(u i) + 1 : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (u i))
  exact (MvPolynomial.mem_support_iff.mp ha) ((mul_eq_zero.mp reads).resolve_right nz)

theorem rayPolynomialPartial_degree {I K : Type} [CommSemiring K]
    (P : MvPolynomial I K) (i : I) (nonzero : 0 < P.totalDegree) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_lt_iff nonzero]
  intro m hm
  have h : (P.coeff (m + single i 1)) ≠ 0 := by
    intro hz
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [coeff_pderiv, hz, zero_mul])
  have le : Finsupp.degree (m + Finsupp.single i 1) ≤ P.totalDegree :=
    le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  have degreeAdd : Finsupp.degree (m + Finsupp.single i 1) = Finsupp.degree m + 1 := by
    rw [map_add, degree_single]
  rw [degreeAdd] at le
  exact Nat.lt_of_succ_le le


end ArticleI.Manuscript
