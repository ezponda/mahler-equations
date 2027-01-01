import Exact.Dimension
import Exact.Difference

/-! A dependence in a quotient gives a formally nonzero polynomial in
the differences. There is no assumption of independence in the quotient. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {δ A : Type} [Fintype δ] [CommRing A] [Algebra K A]
variable {m N : ℕ}

def columnExp (t : Columns δ m N) : Option δ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun
    | none => t.1.val
    | some i => (t.2 i).val)

theorem columnInj : Function.Injective (columnExp (δ:=δ) (m:=m) (N:=N)) := by
  intro t u e
  exact Prod.ext (Fin.ext (DFunLike.congr_fun e none))
    (funext fun i => Fin.ext (DFunLike.congr_fun e (some i)))

def columnPoly (c : Columns δ m N → K) : Form δ :=
  ∑ t, monomial (columnExp t) (c t)

theorem columnNonzero {c : Columns δ m N → K} (nz : ∃ t, c t ≠ 0) : columnPoly c ≠ 0 := by
  obtain ⟨i,hi⟩ := nz
  intro h
  have e := congrArg (fun Q => AddMonoidAlgebra.coeff Q (columnExp i)) h
  rw [columnPoly,coeff_sum,MvPolynomial.coeff_zero, Finsupp.zero_apply,sum_eq_single i] at e
  · exact hi (by simpa using e)
  · intro j _ ne;rw [coeff_monomial,if_neg (fun h => ne (columnInj h))]
  · simp

theorem columnDegrees (c : Columns δ m N → K) :
    Degrees N (Fintype.card δ*m) (columnPoly c) := by
  apply degreesSum
  intro t _ i hi
  have e : columnExp t = i := by
    by_contra v
    exact mem_support_iff.mp hi (by simp [coeff_monomial,v])
  subst i
  rw [Finsupp.degree_eq_sum,Fintype.sum_option]
  have u := Finset.sum_le_sum (s:=univ) (fun j _ => Nat.le_of_lt_succ (t.2 j).isLt)
  have b : ∑ i, (t.2 i).val ≤ Fintype.card δ*m := by simpa using u
  change t.1.val ≤ N ∧ t.1.val+(∑ i, (t.2 i).val) ≤ Fintype.card δ*m+t.1.val
  exact ⟨Nat.le_of_lt_succ t.1.isLt,by omega⟩

def assign (z : A) (v : δ → A) : Option δ → A
  | none => z
  | some i => v i

theorem columnEval (z : A) (v : δ → A) (c : Columns δ m N → K) :
    aeval (assign z v) (columnPoly c) =
    ∑ i, c i • (z^i.1.val * powers v (fun j => (i.2 j).val)) := by
  rw [columnPoly,map_sum]
  apply sum_congr rfl
  intro i _
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option,Algebra.smul_def]
  rfl
end ArticleI
