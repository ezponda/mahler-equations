import ArticleOne.I4ContactoAngleFejerProduct
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def forwardMean (n : ℕ) (f : ℕ → ℂ) : ℂ :=
  (n:ℂ)⁻¹ * ∑ a : Fin n, f (a.val+1)

theorem forwardMean_phase (n : ℕ) (x : ℝ) :
    forwardMean n (fun a => phaseExp ((a:ℝ)*x)) = phaseExp x * phaseAverage n x := by
  simp only [forwardMean,phaseAverage,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul,phaseExp_add,← sum_mul]
  ring

theorem fejerTwist {ι : Type} [Fintype ι] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (R : ι → ℕ) (θ : ℝ) (h : ℤ) {δ : ℝ} (pδ : 0 < δ)
    (gap : ∀ a b : ι → Fin m,
      δ ≤ circleDistance ((h+productFrequency R a-productFrequency R b:ℤ)*θ)) :
    ‖forwardMean n (fun l => (fejerProduct m R ((l:ℝ)*θ):ℂ)*phaseExp ((l:ℝ)*h*θ))‖ ≤
      1/(2*(n:ℝ)*δ) := by
  let w (a b : ι → Fin m) :=
    forwardMean n (fun l => phaseExp ((l:ℝ)*((h+productFrequency R a-productFrequency R b:ℤ)*θ)))
  let d := Fintype.card (ι → Fin m)
  have pd : 0 < d := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hm⟩⟩
  have move (l : ℕ) (a b : ι → Fin m) :
      phaseExp ((productFrequency R a-productFrequency R b:ℤ)*((l:ℝ)*θ)) *
        phaseExp ((l:ℝ)*(h*θ)) =
          phaseExp ((l:ℝ)*((h+productFrequency R a-productFrequency R b:ℤ)*θ)) := by
    rw [← phaseExp_add]
    push_cast
    ring_nf
  have e : forwardMean n (fun l =>
      (fejerProduct m R ((l:ℝ)*θ):ℂ)*phaseExp ((l:ℝ)*h*θ)) =
      ((d:ℂ)⁻¹)^2 * ∑ a, ∑ b, w a b := by
    simp only [w,forwardMean,fejerProduct_expansion,d,mul_assoc,sum_mul,move]
    simp_rw [← mul_sum]
    rw [mul_left_comm]
    congr 2
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
  rw [e,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have bd (a b : ι → Fin m) : ‖w a b‖ ≤ 1/(2*(n:ℝ)*δ) := by
    dsimp only [w]
    rw [forwardMean_phase,norm_mul,phaseExp_norm,one_mul]
    exact phaseAverage_gap hn pδ (gap a b)
  have z : ‖∑ a, ∑ b, w a b‖ ≤ (d:ℝ)^2*(1/(2*(n:ℝ)*δ)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => norm_sum_le _ _).trans ?_)
    refine (sum_le_sum fun a _ => (sum_le_sum fun b _ => bd a b)).trans_eq ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,d]
    ring
  refine (mul_le_mul_of_nonneg_left z (by positivity)).trans_eq ?_
  have nonzero : (d:ℝ) ≠ 0 := by exact_mod_cast pd.ne'
  field_simp [nonzero]
