import Exact.FixedTest

/-! Filtered coefficients in the slow functions. The height is a degree
in z. The second parameter always bounds the total slow degree. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {Y I : Type} {y : Y → Series} {h H d e n p : ℕ} {u v : Series}

def slowSpace (y : Y → Series) (h d : ℕ) : Submodule K Series where
  carrier := {u | ∃ P : Form Y, Degrees h d P ∧ aeval (assign PowerSeries.X y) P = u}
  zero_mem' := ⟨0,by simp [Degrees],map_zero _⟩
  add_mem' := by
    rintro u v ⟨P,a,rfl⟩ ⟨Q,b,rfl⟩
    exact ⟨_,degreesAdd a b,map_add _ _ _⟩
  smul_mem' := by
    rintro c u ⟨P,a,rfl⟩
    refine ⟨C c*P,?_,by rw [map_mul,aeval_C,Algebra.smul_def]⟩
    simpa using degreesMul (degreesConst (h:=0) (d:=0) c) a

theorem slowRaise (a : u ∈ slowSpace y h d) (le : h ≤ H) (t : d ≤ e) :
    u ∈ slowSpace y H e := by
  obtain ⟨P,q,rfl⟩ := a
  exact ⟨P,degreesRaise q le t,rfl⟩

theorem slowMul (a : u ∈ slowSpace y h d) (b : v ∈ slowSpace y H e) :
    u*v ∈ slowSpace y (h+H) (d+e) := by
  obtain ⟨P,t,rfl⟩ := a
  obtain ⟨Q,s,rfl⟩ := b
  exact ⟨_,degreesMul t s,map_mul _ _ _⟩

theorem slowPow (a : u ∈ slowSpace y h d) (n : ℕ) :
    u^n ∈ slowSpace y (h*n) (d*n) := by
  obtain ⟨P,t,rfl⟩ := a
  exact ⟨_,degreesPow t n,map_pow _ _ _⟩

theorem slowProd (s : Finset I) (f : I → Series) (a : ∀ i, f i ∈ slowSpace y h d) :
    ∏ i ∈ s, f i ∈ slowSpace y (s.card*h) (s.card*d) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact ⟨1,by simpa using
      (degreesConst (ι:=Y) (h:=0) (d:=0) 1),map_one _⟩
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.succ_mul,mul_comm (f i)]
    exact slowMul ih (a i)

def shortZ (h : ℕ) (u : Series) := ∃ D : Polynomial K, D.natDegree ≤ h ∧ (D:Series) = u

theorem shortSlow (a : shortZ h u) (y : Y → Series) : u ∈ slowSpace y h 0 := by
  obtain ⟨D,t,rfl⟩ := a
  exact ⟨_,degreesRaise (degreesInZ D) t le_rfl,atFixedZ y D⟩

theorem shortAdd (a : shortZ h u) (b : shortZ h v) : shortZ h (u+v) := by
  obtain ⟨D,t,rfl⟩ := a
  obtain ⟨E,s,rfl⟩ := b
  exact ⟨D+E,(Polynomial.natDegree_add_le _ _).trans (max_le t s),Polynomial.coe_add _ _⟩

theorem shortSum (s : Finset I) (f : I → Series) (a : ∀ i ∈ s, shortZ h (f i)) :
    shortZ h (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact ⟨0,by simp,by simp⟩
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact shortAdd (a _ (mem_insert_self _ _)) (ih fun j hj => a j (mem_insert_of_mem hj))

theorem germBudget {P : Form Y} (deg : Degrees h d P) (a : Y →₀ ℕ) :
    shortZ h (mvCoeff a (toGerm P)) := by
  rw [toGerm,coeff_sum]
  apply shortSum
  intro i hi
  rw [coeff_monomial]
  split
  · exact ⟨Polynomial.C (P.coeff i) * Polynomial.X ^ i none,
      Polynomial.natDegree_mul_le.trans (by simpa using (deg i hi).1),
      by rw [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,
        PowerSeries.smul_eq_C_mul]⟩
  exact ⟨0,by simp,by simp⟩

def rowTestZ (h : ℕ) (x : I → Series) [Fintype I] :=
  ∀ (u : I → Series) (v : Series), (∀ i, shortZ h (u i)) → shortZ h v →
    (∑ i, u i * x i) = v → ∀ i, u i = 0

theorem slowRow [Fintype Y] [Fintype I] (hp : p.Prime) (fix : ∀ j, y j ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) {x : I → Series} (rat : ∀ i, x i ∈ rational)
    (test : rowTestZ h x) (A : I → Series) (b : Series)
    (a : ∀ i, A i ∈ slowSpace y h d) (t : b ∈ slowSpace y h d)
    (eq : (∑ i, A i*x i) = b) : ∀ i, A i = 0 := by
  choose P deg ev using (show ∀ i, ∃ P : Form Y, Degrees h d P ∧
    aeval (assign PowerSeries.X y) P = A i from a)
  obtain ⟨B,bd,rfl⟩ := t
  let Q : GermPoly Y := (∑ i, C (x i)*toGerm (P i)) - toGerm B
  have zero : Q = 0 := by
    apply fixedFreedom hp fix li
    · apply regularSub _ (germRegular B)
      intro m
      rw [coeff_sum]
      exact rational.sum_mem fun i _ =>
        regularMul (regularConst (rat i)) (germRegular (P i)) m
    unfold Q
    rw [map_sub,map_sum,germValue,sub_eq_zero,← eq]
    exact sum_congr rfl fun i _ => by rw [map_mul,eval_C,germValue,ev,mul_comm]
  intro i
  have he : toGerm (P i) = 0 := by
    ext1 m
    rw [MvPolynomial.coeff_zero, Finsupp.zero_apply]
    refine test (fun j => mvCoeff m (toGerm (P j))) (mvCoeff m (toGerm B))
      (fun j => germBudget (deg j) m) (germBudget bd m) ?_ i
    have e := congrArg (fun Q => AddMonoidAlgebra.coeff Q m) zero
    unfold Q at e
    rw [coeff_sub,coeff_sum,MvPolynomial.coeff_zero, Finsupp.zero_apply,sub_eq_zero] at e
    rw [← e]
    exact sum_congr rfl fun j _ => by rw [coeff_C_mul,mul_comm]
  rw [← ev i,← germValue,he,map_zero]
end ArticleI
