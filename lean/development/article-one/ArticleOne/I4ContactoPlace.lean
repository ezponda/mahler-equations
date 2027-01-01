import ArticleOne.I4ContactoLocalTail
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {H G J : ℕ}

structure LocalCosts (H G : ℕ) where
  r : ℝ
  e : ℝ
  ρ : ℝ
  η : ℝ
  err : ℝ
  A : ℝ
  B : ℝ
  pos : 0 < r
  ep : 0 ≤ e
  rp : 0 ≤ ρ
  place : η = 0 ∨ η = 1
  room : 2*err + log ((1-exp (-(r/2)))⁻¹) + log 2 ≤ (r/2-e*ρ)*G
  small : err ≤ H
  ap : 0 ≤ A
  bp : 0 ≤ B

def LocalCosts.rate (p : LocalCosts H G) (J : ℕ) :=
  p.A+p.r*J+p.e*p.ρ+1+log 2+p.B

theorem atPlace (p : LocalCosts H G) (gh : G < H)
    (Q R V z U : F) (c : ℕ → F) (w : ℕ) (wh : w+G < J*H)
    (norm : ‖z‖ = exp (-p.r)) (sum : HasSum (fun n => c n*z^n) U)
    (id : Q*U = R*V) (q : exp (-(p.A*H)) ≤ ‖Q‖) (v : ‖V‖ ≤ exp (p.B*H))
    (initial : ∀ i < w, c i = 0) (gap : ∀ j, 0 < j → j ≤ G → c (w+j) = 0)
    (lead : exp (-((p.e-p.η)*p.ρ*G+p.err)) ≤ ‖c w‖)
    (growth : ∀ j, G < j → ‖c (w+j)‖ ≤ exp (p.η*p.ρ*G+p.err+p.r/2*j)) :
    exp (-(p.rate J*H)) ≤ ‖R‖ := by
  obtain ⟨t,eq,rest⟩ := localTail c z U w G p.pos norm sum initial gap growth
  rw [eq] at id
  have pos := p.pos
  have l : 0 < (1-exp (-(p.r/2)))⁻¹ := inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  have dom : ‖t‖ ≤ exp (-(((p.e-p.η)*p.ρ*G+p.err)+log 2)) := by
    refine rest.trans ?_
    conv_lhs => rhs; rw [← exp_log l]
    rw [← exp_add,exp_le_exp]
    linarith [p.room]
  have alpha : exp (-(p.r*w)) ≤ ‖z^w‖ := by
    rw [norm_pow,norm,← exp_nat_mul]; exact le_of_eq (by congr 1;ring)
  apply le_trans _ (transferTail _ _ _ _ _ _ w id q alpha lead dom le_rfl v)
  rw [exp_le_exp]
  have hp : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have ep := p.ep
  have rp := p.rp
  have hη : 0 ≤ p.η := by rcases p.place with h|h <;> rw [h] <;> norm_num
  have a : (w:ℝ) ≤ J*(H:ℝ) := by exact_mod_cast (show w ≤ J*H by omega)
  have b : (G:ℝ) ≤ H := by exact_mod_cast gh.le
  unfold LocalCosts.rate
  linarith [p.small,mul_le_mul_of_nonneg_left a pos.le,
    mul_le_mul_of_nonneg_left b (mul_nonneg ep rp),
    show 0 ≤ p.η*p.ρ*G by positivity,mul_le_mul_of_nonneg_left hp (log_pos (by norm_num : (1:ℝ)<2)).le]
