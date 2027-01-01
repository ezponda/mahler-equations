import ArticleOne.I4DescensoFibData
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

namespace I4Descenso.Fib
open Finset Nat
open scoped Classical
noncomputable section

/-- Reindex an absolutely summable family of weighted powers by the product
of its two positive indices. -/
theorem sumOverDivisorsOfSummable {x : ℝ} (a : ℕ → ℕ → ℝ)
    (conv : Summable (fun z : ℕ+ × ℕ+ => ‖a z.1 z.2 * x^(z.1.val*z.2.val)‖)) :
    (∑' n : ℕ, (∑ s ∈ n.divisors, a s (n/s)) * x^n) =
      ∑' s : ℕ+, ∑' r : ℕ+, a s r * x^(s.val*r.val) := by
  let f (z : ℕ+ × ℕ+) := a z.1 z.2 * x^(z.1.val*z.2.val)
  have hf : Summable f := conv.of_norm
  let g (z : Σ n : ℕ+, Nat.divisorsAntidiagonal n) :=
    a z.2.val.1 z.2.val.2 * x^z.1.val
  have eq (z : Σ n : ℕ+, Nat.divisorsAntidiagonal n) :
      f (sigmaAntidiagonalEquivProd z) = g z := by
    change a z.2.val.1 z.2.val.2 *
      x^((divisorsAntidiagonalFactors z.1 z.2).1.val*(divisorsAntidiagonalFactors z.1 z.2).2.val) =
        a z.2.val.1 z.2.val.2 * x^z.1.val
    exact congrArg (fun k : ℕ => a z.2.val.1 z.2.val.2 * x^k)
      (divisorsAntidiagonalFactors_eq z.2)
  have sg : Summable g := by
    have h := (sigmaAntidiagonalEquivProd.summable_iff).mpr hf
    simpa only [Function.comp_def,eq] using h
  have hpos : (∑' n : ℕ+, (∑ s ∈ (n:ℕ).divisors, a s ((n:ℕ)/s)) * x^n.val) =
      ∑' s : ℕ+, ∑' r : ℕ+, a s r * x^(s.val*r.val) := by
    calc
      _ = ∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal n, g ⟨n,p⟩ := by
        apply tsum_congr
        intro n
        simp only [tsum_fintype,Finset.univ_eq_attach,g,Finset.sum_mul]
        rw [Finset.sum_attach _ (fun p : ℕ × ℕ => a p.1 p.2 * x^n.val),
          Nat.sum_divisorsAntidiagonal (fun i j => a i j * x^n.val)]
      _ = ∑' z, g z := sg.tsum_sigma.symm
      _ = ∑' z, f z := by
        rw [← sigmaAntidiagonalEquivProd.tsum_eq f]
        exact tsum_congr fun z => (eq z).symm
      _ = _ := hf.tsum_prod
  rw [← hpos]
  symm
  exact tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ => (∑ s ∈ n.divisors, a s (n/s)) * x^n)
    (by simp)

/-- Bounded real coefficients can be regrouped over the positive divisors of
each degree, with absolute convergence of the two-index sum. -/
theorem sumOverDivisors {x : ℝ} (pos : 0 ≤ x) (lt : x < 1)
    (a : ℕ → ℕ → ℝ) {C : ℝ} (bound : ∀ i j, ‖a i j‖ ≤ C) :
    (∑' n : ℕ, (∑ s ∈ n.divisors, a s (n/s)) * x^n) =
      ∑' s : ℕ+, ∑' r : ℕ+, a s r * x^(s.val*r.val) := by
  let f (z : ℕ+ × ℕ+) := a z.1 z.2 * x^(z.1.val*z.2.val)
  have gs : Summable (fun z : ℕ+ × ℕ+ => x^(z.1.val*z.2.val)) := by
    have e : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg pos]
    simpa only [pow_zero,one_mul] using (summable_prod_mul_pow 0 e)
  have nf : Summable (fun z => ‖f z‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (gs.mul_left C)
    intro z
    dsimp only [f]
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg pos _)]
    exact mul_le_mul_of_nonneg_right (bound _ _) (pow_nonneg pos _)
  exact sumOverDivisorsOfSummable a nf

def kernelFour (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem kernelFour_odd (n : ℕ) : kernelFour (2*n+1) = (-1:ℝ)^n := by
  induction n with
  | zero => norm_num [kernelFour]
  | succ n ih =>
    rw [pow_succ,← ih]
    unfold kernelFour
    by_cases h : n % 2 = 0
    · have h1 : (2*n+1)%4 = 1 := by omega
      have h3 : (2*(n+1)+1)%4 = 3 := by omega
      simp [h1,h3]
    · have h3 : (2*n+1)%4 = 3 := by omega
      have h1 : (2*(n+1)+1)%4 = 1 := by omega
      simp [h1,h3]

theorem tsum_kernelFour {x : ℝ} (pos : 0 ≤ x) (lt : x < 1) :
    (∑' r : ℕ+, kernelFour r.val * x^r.val) = x / (1 + x^2) := by
  rw [tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ => kernelFour n*x^n) (by norm_num [kernelFour])]
  have inj : Function.Injective (fun n : ℕ => 2*n+1) := by intro n m h; dsimp at h; omega
  rw [← inj.tsum_eq (fun n hn => ?_)]
  · have eq (n : ℕ) : kernelFour (2*n+1) * x^(2*n+1) = x * (-x^2)^n := by
      rw [kernelFour_odd,pow_succ,pow_mul]
      calc
        _ = ((-1:ℝ)^n * (x^2)^n) * x := by ring
        _ = _ := by rw [← mul_pow]; ring
    simp only [eq,tsum_mul_left]
    rw [tsum_geometric_of_abs_lt_one]
    · simp [div_eq_mul_inv]
    · rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
      nlinarith
  · have odd : n % 2 ≠ 0 := by
      intro h
      have e1 : n % 4 ≠ 1 := by omega
      have e3 : n % 4 ≠ 3 := by omega
      exact hn (by simp [kernelFour,e1,e3])
    exact ⟨n/2,by dsimp; omega⟩

theorem tsum_lambertKernel {x : ℝ} (pos : 0 ≤ x) (lt : x < 1) :
    (∑' r : ℕ+, x^r.val) = x / (1 - x) := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => x^n)]
  simp only [pow_add,pow_one,tsum_mul_right,tsum_geometric_of_lt_one pos lt]
  rw [div_eq_mul_inv,mul_comm]

end
end I4Descenso.Fib
