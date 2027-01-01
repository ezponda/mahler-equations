import ArticleOne.I4BaseGrade
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset PowerSeries
open scoped Classical
variable {α x y : ℂ} {F G : PowerSeries ℂ}

def Represents (α : ℂ) (F : PowerSeries ℂ) (x : ℂ) :=
  Summable (fun n => ‖coeff n F * α^n‖) ∧ HasSum (fun n => coeff n F * α^n) x

theorem Represents.mul (h : Represents α F x) (g : Represents α G y) :
    Represents α (F*G) (x*y) := by
  let f := fun n => coeff n F * α^n
  let u := fun n => coeff n G * α^n
  have eq (n : ℕ) : coeff n (F*G)*α^n =
      ∑ z ∈ HasAntidiagonal.antidiagonal n, f z.1 * u z.2 := by
    rw [coeff_mul,sum_mul]
    apply sum_congr rfl
    intro z hz
    rw [← HasAntidiagonal.mem_antidiagonal.mp hz,pow_add]
    unfold f u
    ring
  unfold Represents
  simp_rw [eq]
  have s := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 g.1
  refine ⟨s,?_⟩
  have v := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 g.1
  rw [h.2.tsum_eq,g.2.tsum_eq] at v
  exact v.symm ▸ s.of_norm.hasSum

theorem repsX (α : ℂ) (n : ℕ) : Represents α (X^n) (α^n) := by
  have e (k) : coeff k (X^n : PowerSeries ℂ) * α^k = if k = n then α^n else 0 := by
    by_cases h : k = n <;> simp [coeff_X_pow,h,eq_comm]
  unfold Represents
  simp_rw [e]
  exact ⟨summable_of_ne_finset_zero (s := {n}) (fun k h => by simp_all),
    hasSum_ite_eq _ _⟩

theorem Represents.pow (h : Represents α F x) (n : ℕ) : Represents α (F^n) (x^n) := by
  induction n with
  | zero => simpa using repsX α 0
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem repsProd {ι : Type} (F : ι → PowerSeries ℂ) (x : ι → ℂ)
    (h : ∀ i, Represents α (F i) (x i)) (s : Finset ι) :
    Represents α (∏ i ∈ s, F i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using repsX α 0
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i).mul ih

variable {ι I : Type} [Fintype I]

def plug (x : ι → ℂ) (α : ℂ) (t : I → ℕ) (e : I → ι →₀ ℕ) (z : I → ℂ) :=
  ∑ j, z j * ((∏ i ∈ (e j).support, x i ^ e j i)*α^t j)

theorem plugSum (F : ι → PowerSeries ℂ) (x : ι → ℂ)
    (h : ∀ i, Represents α (F i) (x i)) (t : I → ℕ) (e : I → ι →₀ ℕ) (z : I → ℂ) :
    HasSum (fun n => coeff n (auxiliary F t e z) * α^n) (plug x α t e z) := by
  have v (j) := ((repsProd (fun i => F i ^ e j i) (fun i => x i ^ e j i)
    (fun i => (h i).pow _) (e j).support).mul (repsX α (t j))).2.mul_left (z j)
  apply (hasSum_sum (s := univ) (fun j _ => v j)).congr_fun
  intro n
  simp [auxiliary,sum_mul,smul_eq_mul,mul_assoc]
end I4Base.First
