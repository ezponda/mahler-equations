import ArticleOne.I4DescensoFibEvaluation

namespace I4Descenso.Lambert
open ArticleI Finset PowerSeries Mesh Nat
noncomputable section

/-- Polynomial growth of integer weights, with an explicit nonnegative
constant and the same cutoff convention as WeightBound. -/
def PolynomialGrowth (ω : ℕ → ℤ) : Prop :=
  ∃ C p : ℕ, ∀ n : ℕ, (ω n).natAbs ≤ C*(n+2)^p

def term (x : ℝ) (ω : ℕ → ℤ) (n : ℕ) : ℝ :=
  (ω n:ℝ) * (x^n / (1-x^n))

theorem summablePairs {x : ℝ} (hx : ‖x‖ < 1) {ω : ℕ → ℤ} (growth : PolynomialGrowth ω) :
    Summable (fun z : ℕ+ × ℕ+ => ‖(ω z.1.val:ℝ) * x^(z.1.val*z.2.val)‖) := by
  obtain ⟨C,p,cap⟩ := growth
  let g (z : ℕ+ × ℕ+) := (z.1.val:ℝ)^p * ‖x‖^(z.1.val*z.2.val)
  have gs : Summable g := by
    have e : ‖‖x‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg x)]
    have sh := (Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr (summable_prod_mul_pow p e)
    change Summable (fun z : ℕ+ × ℕ+ => (z.1.val:ℝ)^p * ‖x‖^(z.2.val*z.1.val)) at sh
    simpa only [g, mul_comm (_ : ℕ) (_ : ℕ)] using sh
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (gs.mul_left ((C:ℝ)*3^p))
  intro z
  have one : (1:ℝ) ≤ z.1.val := by exact_mod_cast z.1.2
  have up : (z.1.val:ℝ)+2 ≤ 3*(z.1.val:ℝ) := by linarith
  have wt : ‖(ω z.1.val:ℝ)‖ ≤ (C:ℝ)*((z.1.val:ℝ)+2)^p := by
    rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast cap z.1.val
  have wt' := wt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) up p)
    (Nat.cast_nonneg C))
  rw [mul_pow,← mul_assoc] at wt'
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right wt' (pow_nonneg (norm_nonneg _) _)).trans_eq (by
    simp only [g,mul_assoc])

theorem positiveKernel {x : ℝ} (hx : ‖x‖ < 1) :
    (∑' r : ℕ+, x^r.val) = x / (1-x) := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => x^n)]
  simp only [pow_add,pow_one,tsum_mul_right,tsum_geometric_of_norm_lt_one hx]
  rw [div_eq_mul_inv,mul_comm]

theorem rowSum {x : ℝ} (hx : ‖x‖ < 1) (ω : ℕ → ℤ) (s : ℕ+) :
    (∑' r : ℕ+, (ω s.val:ℝ)*x^(s.val*r.val)) = term x ω s.val := by
  have h : ‖x^s.val‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx s.2.ne'
  unfold term
  simp only [pow_mul,tsum_mul_left,positiveKernel h]

theorem termSummable {x : ℝ} (hx : ‖x‖ < 1) {ω : ℕ → ℤ} (growth : PolynomialGrowth ω) :
    Summable (term x ω) := by
  let f (z : ℕ+ × ℕ+) := (ω z.1.val:ℝ) * x^(z.1.val*z.2.val)
  have absolute : Summable (fun z : ℕ+ × ℕ+ => ‖f z‖) := summablePairs hx growth
  obtain ⟨inn,out⟩ := (summable_prod_of_nonneg (fun z => norm_nonneg (f z))).mp absolute
  apply summable_pnat_iff_summable_nat.mp
  apply Summable.of_norm_bounded out
  intro s
  rw [← rowSum hx ω s]
  exact norm_tsum_le_tsum_norm (inn s)

theorem termSum_eq_pairs {x : ℝ} (hx : ‖x‖ < 1) (ω : ℕ → ℤ) :
    (∑' s : ℕ+, ∑' r : ℕ+, (ω s.val:ℝ)*x^(s.val*r.val)) = ∑' n : ℕ, term x ω n := by
  simp only [rowSum hx]
  exact tsum_pnat_eq_tsum_of_eq_zero (f := term x ω) (by simp [term])

variable {S : Alphabet} {I : Type}

/-- Evaluation of the order-zero Lambert column, including real negative x. -/
theorem columnValue (L : Columns S I) (i : I) (hi : L.f i ≠ 0) (hk : L.order i = 0)
    (ω : ℕ → ℤ) (growth : PolynomialGrowth ω)
    (psi : ∀ s r, L.psi i s r = (ω s:ℚ))
    (supp : ∀ s, ω s ≠ 0 → 0 < s ∧ s.primeFactors ⊆ S)
    {x : ℝ} (hx : ‖x‖ < 1) :
    valueAt (x:ℂ) (input L i) = ((∑' n : ℕ, term x ω n) : ℝ) := by
  let a (s _r : ℕ) := (ω s:ℝ)
  have coeffs (n : ℕ) : ((coeff n (input L i):ℚ):ℝ) =
      ∑ s ∈ n.divisors, a s (n/s) := by
    have hp (s r : ℕ) : ((L.psi i s r:ℚ):ℝ) = (ω s:ℝ) * 1 := by
      rw [psi, Rat.cast_intCast,mul_one]
    simpa only [one_mul,mul_one,a] using Fib.orderZeroColumnCoeffs L i hi hk ω (fun _ => 1) hp supp n
  calc
    valueAt (x:ℂ) (input L i) = ((∑' n : ℕ, (∑ s ∈ n.divisors, a s (n/s))*x^n) : ℝ) := by
      rw [valueAt,Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      rw [Complex.ofReal_mul,Complex.ofReal_pow,← coeffs]
      simp only [termAt,Complex.ofReal_ratCast]
    _ = _ := by
      rw [Fib.sumOverDivisorsOfSummable a (summablePairs hx growth)]
      exact congrArg Complex.ofReal (termSum_eq_pairs hx ω)

end
end I4Descenso.Lambert
