import ArticleOne.BMean
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {k d H B : ℕ}

theorem support_size (Q : ZPoly (Fin k)) (deg : Q.totalDegree ≤ d) :
    Q.support.card ≤ (d+1)^k := by
  let f : ↥Q.support → Fin k → Fin (d+1) := fun s i => ⟨s.val i,Nat.lt_succ_of_le
    ((le_degreeOf_of_mem_support i s.property).trans ((degreeOf_le_totalDegree Q i).trans deg))⟩
  have inj : Function.Injective f := by
    intro s t e
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))
  simpa using Fintype.card_le_of_injective f inj

theorem poly_point (P : Polynomial K) (h : P.natDegree ≤ H)
    (b : ∀ i, smallInt B (P.coeff i)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖P.eval₂ embed z‖ ≤ ((H : ℝ)+1)*B := by
  rw [Polynomial.eval₂_eq_sum_range]
  apply (norm_sum_le _ _).trans
  have E (i : ℕ) : ‖embed (P.coeff i)*z^i‖ ≤ (B : ℝ) := by
    obtain ⟨n,e,l⟩ := b i
    rw [← e,map_intCast,norm_mul,norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    rw [Complex.norm_intCast]
    exact_mod_cast (show |n| ≤ (B : ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast l)
  apply (Finset.sum_le_sum (g := fun _ => (B : ℝ)) (fun i _ => E i)).trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  gcongr

def atPoint (Q : ZPoly (Fin k)) (z : ℂ) (y : Fin k → ℂ) :=
  Q.eval₂ (Polynomial.eval₂RingHom embed z) y

def front (k d H B : ℕ) : ℝ := ((d : ℝ)+1)^k * (((H : ℝ)+1)*B)

theorem atPoint_bound (Q : ZPoly (Fin k)) (deg : Q.totalDegree ≤ d)
    (h : ∀ s, (Q.coeff s).natDegree ≤ H)
    (b : ∀ s i, smallInt B ((Q.coeff s).coeff i)) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (y : Fin k → ℂ) {A : ℝ} (p : 1 ≤ A) (hy : ∀ i, Real.sqrt ‖y i‖ ≤ A) :
    ‖atPoint Q z y‖ ≤ front k d H B * A^(2*d) := by
  rw [atPoint,eval₂_eq]
  apply (norm_sum_le _ _).trans
  have E (s : Fin k →₀ ℕ) (hs : s ∈ Q.support) :
      ‖Polynomial.eval₂RingHom embed z (Q.coeff s) * ∏ i ∈ s.support, y i ^ s i‖ ≤
        (((H : ℝ)+1)*B)*A^(2*d) := by
    rw [norm_mul,norm_prod,pow_mul]
    apply mul_le_mul (poly_point _ (h s) (b s) z hz) _ (by positivity) (by positivity)
    calc
      _ ≤ ∏ i ∈ s.support, (A^2)^s i := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (Real.sqrt_le_iff.mp (hy i)).2 _
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (one_le_pow₀ p) ((le_totalDegree hs).trans deg)
  apply (Finset.sum_le_sum E).trans
  rw [Finset.sum_const,nsmul_eq_mul,front,mul_assoc (((d : ℝ)+1)^k)]
  apply mul_le_mul_of_nonneg_right _ (by have := zero_le_one.trans p; positivity)
  exact_mod_cast support_size Q deg
end I6B
