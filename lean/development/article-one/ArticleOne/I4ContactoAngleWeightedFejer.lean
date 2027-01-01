import ArticleOne.I4ContactoAngleFejerTwist
import ArticleOne.I4ContactoAngleFejerMean
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem forwardRealMean_mono {n : ℕ} {u v : ℕ → ℝ}
    (h : ∀ l, 0 < l → l ≤ n → u l ≤ v l) :
    forwardRealMean n u ≤ forwardRealMean n v :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h _ (Nat.succ_pos a.val)
    (Nat.succ_le_of_lt a.isLt))) (by positivity)

theorem forwardMean_re (n : ℕ) (u : ℕ → ℂ) :
    (forwardMean n u).re = forwardRealMean n (fun l => (u l).re) := by
  simp [forwardMean,forwardRealMean,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,Complex.re_sum]

theorem weightedFejerMean {n k : ℕ} (hk : 0 < k) (W : ℕ → ℝ) (x E : ℝ) (pE : 0 ≤ E)
    (twisted : ∀ a b : Fin k, a ≠ b →
      ‖forwardMean n (fun l => (W l:ℂ)*phaseExp (((a.val:ℝ)-b.val)*(l*x)))‖ ≤ E) :
    forwardRealMean n (fun l => W l*fejer k (l*x)) ≤
      (k:ℝ)⁻¹ * forwardRealMean n W + E := by
  let f (a b : Fin k) (l : ℕ) := (W l:ℂ)*phaseExp (((a.val:ℝ)-b.val)*(l*x))
  let G (a b : Fin k) := forwardMean n (f a b)
  let A := forwardRealMean n W
  have eq : ((forwardRealMean n (fun l => W l*fejer k (l*x))):ℂ) =
      ((k:ℂ)⁻¹)^2 * ∑ a, ∑ b, G a b := by
    simp only [forwardRealMean,G,forwardMean,f,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_sum,Complex.ofReal_natCast,fejer_expansion]
    simp_rw [mul_left_comm (↑(W _) : ℂ),mul_sum]
    simp_rw [← mul_sum]
    rw [mul_left_comm]
    congr 2
    simp_rw [mul_sum]
    change (∑ l : Fin n, ∑ a : Fin k, ∑ b : Fin k, f a b (l.val+1)) =
      ∑ a : Fin k, ∑ b : Fin k, ∑ l : Fin n, f a b (l.val+1)
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    exact sum_comm
  have diag (a : Fin k) : (G a a).re = A := by
    dsimp only [G]
    rw [forwardMean_re]
    simp only [f,sub_self,zero_mul,phaseExp_zero,mul_one,Complex.ofReal_re,A]
  have major (a b : Fin k) : (G a b).re ≤ (if a=b then A else 0)+E := by
    by_cases h : a = b
    · subst b
      rw [diag,ite_eq_left rfl]
      linarith
    · rw [if_neg h,zero_add]
      exact (Complex.re_le_norm _).trans (twisted a b h)
  have s := sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin k))) =>
    sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin k))) => major a b))
  have er := congrArg Complex.re eq
  simp only [Complex.ofReal_re,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,Complex.re_sum,
    zero_mul,sub_zero] at er
  rw [er]
  refine (mul_le_mul_of_nonneg_left s (sq_nonneg _)).trans_eq ?_
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have kn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [kn]
  ring
