import Exact.Inputs

/-! Separate z-degree and total degree in the tuple variables. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical Pointwise
abbrev Form (ι : Type) := MvPolynomial (Option ι) K
variable {ι : Type} {h H d e n : ℕ} {P Q : Form ι}

theorem degreesRaise (p : Degrees h d P) (a : h ≤ H) (b : d ≤ e) : Degrees H e P := by
  intro i hi
  obtain ⟨u,v⟩ := p i hi
  exact ⟨u.trans a,v.trans (Nat.add_le_add_right b _)⟩

theorem degreesAdd (p : Degrees h d P) (q : Degrees h d Q) : Degrees h d (P+Q) := by
  intro i hi
  exact (Finset.mem_union.mp (support_add hi)).elim (p i) (q i)

theorem degreesConst (c : K) : Degrees h d (C c : Form ι) := by
  intro i hi
  have z : i = 0 := by
    by_contra v
    exact mem_support_iff.mp hi (by simp [coeff_C,Ne.symm v])
  simp [z]

theorem degreesZ : Degrees 1 0 (X none : Form ι) := by
  intro a ha
  rw [support_X,Finset.mem_singleton] at ha
  simp [ha]

theorem degreesVariable (i : ι) : Degrees 0 1 (X (some i) : Form ι) := by
  intro a ha
  rw [support_X,Finset.mem_singleton] at ha
  simp [ha]

theorem degreesMul (p : Degrees h d P) (q : Degrees H e Q) : Degrees (h+H) (d+e) (P*Q) := by
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul P Q hi)
  obtain ⟨u,v⟩ := p a ha
  obtain ⟨r,s⟩ := q b hb
  rw [Finsupp.add_apply,map_add]
  constructor <;> omega

theorem degreesPow (p : Degrees h d P) (n : ℕ) : Degrees (h*n) (d*n) (P^n) := by
  induction n with
  | zero => rw [pow_zero,← map_one (C (σ:=Option ι) (R:=K))];exact degreesConst _
  | succ n ih => rw [pow_succ,Nat.mul_succ,Nat.mul_succ];exact degreesMul ih p

theorem degreesSum {κ : Type} (t : Finset κ) (F : κ → Form ι)
    (a : ∀ i ∈ t, Degrees h d (F i)) : Degrees h d (∑ i ∈ t, F i) := by
  induction t using Finset.induction_on with
  | empty => simp [Degrees]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact degreesAdd (a i (Finset.mem_insert_self _ _))
      (ih fun j hj => a j (Finset.mem_insert_of_mem hj))

def inZ (ι : Type) := Polynomial.aeval (X none : Form ι) (R:=K)

theorem degreesInZ (p : Polynomial K) : Degrees p.natDegree 0 (inZ ι p) := by
  rw [show inZ ι p = _ from Polynomial.aeval_eq_sum_range (X none : Form ι)]
  apply degreesSum
  intro i hi
  rw [Algebra.smul_def]
  exact degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _)
    (degreesPow degreesZ i)) (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (by simp)

theorem seriesInZ (f τ : ι → Series) (p : Polynomial K) :
    aeval (formalInputs f τ) (inZ ι p) = (p : Series) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add,a,b,Polynomial.coe_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
      inZ,Polynomial.aeval_X,Polynomial.aeval_C,aeval_X,formalInputs,
      Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_C]
    rw [AlgHom.commutes]
    rfl
end ArticleI
