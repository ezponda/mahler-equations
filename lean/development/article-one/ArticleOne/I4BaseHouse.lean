import ArticleOne.I4BaseAway
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real
open scoped NumberField Classical
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

theorem normProd (x : 𝓞 K) :
    ((Algebra.norm ℤ x).natAbs:ℝ) = ∏ τ : K →ₐ[ℚ] ℂ, ‖τ x‖ := by
  have t := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
  change algebraMap ℚ ℂ (Algebra.norm ℚ (algebraMap (𝓞 K) K x)) = _ at t
  rw [Algebra.norm_localization (Rₘ := ℚ) (Sₘ := K) ℤ (nonZeroDivisors ℤ)] at t
  have u := congrArg (fun z : ℂ => ‖z‖) t
  simpa [norm_prod] using u

theorem detHouse (A : Matrix ι ι ℂ) (L : ℝ) (h : ∀ i j, ‖A i j‖ ≤ exp L) :
    ‖A.det‖ ≤ exp ((Fintype.card ι:ℝ)*(Fintype.card ι+L)) := by
  let n := Fintype.card ι
  have w (perm : Equiv.Perm ι) : ‖(perm.sign : ℤ) * (∏ i, A (perm i) i)‖ ≤ exp L^n := by
    rw [norm_mul,norm_prod]
    have b : ‖((perm.sign:ℤ):ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (perm.sign) with e|e <;> simp [e]
    rw [b,one_mul]
    simpa [n] using prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg (A (perm i) i))
      (fun i _ => h (perm i) i)
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun perm _ => w perm)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm]
  have fact : (n.factorial:ℝ) ≤ (exp n)^n := by
    apply le_trans (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp n]) _
  apply le_trans (mul_le_mul_of_nonneg_right fact (by positivity))
  rw [← mul_pow,← Real.exp_add,← Real.exp_nat_mul]
end I4Base.Reduction
