import ArticleOne.I4ContactoAngleScoreTailCompare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem binomialMoment (n : ℕ) (u : ℝ) :
    (∑ j ∈ range (n+1), binomialMass n j * exp (u*(2*(j:ℝ)-n))) = (cosh u)^n := by
  rw [cosh_eq,div_pow,add_pow,sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by have v := mem_range.mp hj;omega
  have e : exp (u*(2*(j:ℝ)-n)) = (exp u)^j*(exp (-u))^(n-j) := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,Nat.cast_sub hj']
    congr 1
    ring
  rw [e,binomialMass]
  ring

theorem binomialChernoff (n k : ℕ) {u : ℝ} (pu : 0 ≤ u) :
    binomialTail n k ≤ exp ((n:ℝ)*u^2/2-u*(2*(k:ℝ)-n)) := by
  let c := u*(2*(k:ℝ)-n)
  have st : Icc k n ⊆ range (n+1) := fun j hj => mem_range.mpr (by have h := (mem_Icc.mp hj).2;omega)
  have bound : binomialTail n k*exp c ≤ (cosh u)^n := by
    rw [binomialTail,sum_mul,← binomialMoment]
    refine (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (binomialMass_nonneg n j))).trans
      (sum_le_sum_of_subset_of_nonneg st (fun j _ _ => mul_nonneg (binomialMass_nonneg n j) (exp_pos _).le))
    have hj' : (k:ℝ) ≤ j := Nat.cast_le.mpr (mem_Icc.mp hj).1
    apply exp_le_exp.mpr
    dsimp [c]
    nlinarith only [mul_le_mul_of_nonneg_left hj' pu]
  apply le_of_mul_le_mul_right _ (exp_pos c)
  rw [← exp_add]
  have z := pow_le_pow_left₀ (cosh_pos u).le (cosh_le_exp_half_sq u) n
  rw [← exp_nat_mul] at z
  exact bound.trans (z.trans_eq (by congr 1;unfold c;ring))

theorem binomialTotal (n : ℕ) : ∑ j ∈ range (n+1), binomialMass n j = 1 := by
  simpa using binomialMoment n 0

theorem binomialMedianLower {n k : ℕ} (h : 2*k ≤ n) : (1/2:ℝ) ≤ binomialTail n k := by
  have e : range (n+1) = range k ∪ Icc k n := by
    ext x
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have dis : Disjoint (range k) (Icc k n) :=
    disjoint_left.mpr fun j le ge => (mem_range.mp le).not_ge (mem_Icc.mp ge).1
  have eq := binomialTotal n
  rw [e,sum_union dis] at eq
  have small : (∑ j ∈ range k, binomialMass n j) ≤ binomialTail n k := by
    let r (j : ℕ) := n-j
    have rr (x) (hx : x ∈ range k) (y) (hy : y ∈ range k) (eq : r x = r y) : x=y := by
      have lx := mem_range.mp hx
      have ly := mem_range.mp hy
      unfold r at eq
      omega
    have image : (range k).image r ⊆ Icc k n := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have hi' := mem_range.mp hi
      exact mem_Icc.mpr ⟨by unfold r;omega,Nat.sub_le _ _⟩
    have re (i : ℕ) (hi : i ∈ range k) : binomialMass n i = binomialMass n (r i) := by
      unfold binomialMass r
      rw [Nat.choose_symm (by have v := mem_range.mp hi;omega : i ≤ n)]
    rw [sum_congr rfl re,← sum_image rr]
    exact sum_le_sum_of_subset_of_nonneg image (fun i _ _ => binomialMass_nonneg n i)
  unfold binomialTail at small ⊢
  linarith
