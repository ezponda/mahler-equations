import ArticleOne.I4ContactoAngleFourierPhase
open Real Finset
namespace I4Contacto.Angles
noncomputable section

def phaseAverage (n : ℕ) (x : ℝ) : ℂ :=
  ((n:ℝ)⁻¹) • ∑ a : Fin n, phaseExp ((a.val:ℝ)*x)

def fejer (n : ℕ) (x : ℝ) : ℝ := ‖phaseAverage n x‖^2

theorem fejer_nonneg (n : ℕ) (x : ℝ) : 0 ≤ fejer n x := sq_nonneg _

theorem phaseAverage_unit {n : ℕ} (hn : 0 < n) (x : ℝ) : ‖phaseAverage n x‖ ≤ 1 := by
  rw [phaseAverage,norm_smul,Real.norm_of_nonneg (by positivity)]
  have cap := norm_sum_le (univ : Finset (Fin n)) (fun a => phaseExp ((a.val:ℝ)*x))
  simp only [phaseExp_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at cap
  exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast hn.ne'))

theorem fejer_unit {n : ℕ} (hn : 0 < n) (x : ℝ) : fejer n x ≤ 1 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (phaseAverage_unit hn x) 2).trans_eq (one_pow _)

theorem phaseAverage_gap {n : ℕ} (hn : 0 < n) {x d : ℝ}
    (pd : 0 < d) (gap : d ≤ circleDistance x) :
    ‖phaseAverage n x‖ ≤ 1/(2*(n:ℝ)*d) := by
  let z := phaseExp x
  have naz : 4*d ≤ ‖z-1‖ := (mul_le_mul_of_nonneg_left gap (by norm_num)).trans (phaseExp_gap x)
  have s : ‖(∑ a : Fin n, phaseExp ((a.val:ℝ)*x))‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul,Fin.sum_univ_eq_sum_range (fun a : ℕ => phaseExp ((a:ℝ)*x)) n]
    simp only [phaseExp_nat_mul]
    rw [geom_sum_mul]
    have h := norm_sub_le (z^n) 1
    simpa [z,norm_pow,one_add_one_eq_two] using h
  have t := (mul_le_mul_of_nonneg_left naz (norm_nonneg (∑ a : Fin n, phaseExp ((a.val:ℝ)*x)))).trans s
  rw [phaseAverage,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  have eq : ((n:ℝ)⁻¹ * ‖∑ a : Fin n, phaseExp ((a.val:ℝ)*x)‖)*(2*(n:ℝ)*d) =
      ‖∑ a : Fin n, phaseExp ((a.val:ℝ)*x)‖*(2*d) := by
    have ne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [ne]
    simp only [mul_comm x]
  rw [eq]
  linarith

theorem fejer_gap {n : ℕ} (hn : 0 < n) {x d : ℝ} (pd : 0 < d)
    (gap : d ≤ circleDistance x) : fejer n x ≤ (1/(2*(n:ℝ)*d))^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (phaseAverage_gap hn pd gap) 2

theorem fejer_near {n : ℕ} (hn : 0 < n) {x : ℝ} (near : 8*(n:ℝ)*circleDistance x ≤ 1) :
    (1/4:ℝ) ≤ fejer n x := by
  let y := x-(round x:ℤ)
  have h (a : Fin n) : (1/2:ℝ) ≤ (phaseExp ((a.val:ℝ)*x)).re := by
    have e : phaseExp ((a.val:ℝ)*y) = phaseExp ((a.val:ℝ)*x) := by
      have g := phaseExp_sub_int ((a.val:ℝ)*x) ((a.val:ℤ)*round x)
      push_cast at g
      rw [mul_sub]
      exact g
    rw [← e,phaseExp_re,← cos_abs,← cos_pi_div_three]
    have r : 2*π*((a.val:ℝ)*|y|) ≤ π/3 := by
      have le : (a.val:ℝ) ≤ n := by exact_mod_cast a.isLt.le
      have le' := mul_le_mul_of_nonneg_right le (abs_nonneg y)
      have p : 0 ≤ π := pi_pos.le
      change 8*(n:ℝ)*|y| ≤ 1 at near
      have y' : (n:ℝ)*|y| ≤ 1/8 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left (le'.trans y') p,p]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π),abs_mul,
      abs_of_nonneg (Nat.cast_nonneg a.val)]
    exact r
  have s := sum_le_sum (s:=univ) (fun a _ => h a)
  have t := mul_le_mul_of_nonneg_left s (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  have inv : (n:ℝ)⁻¹ * (n*(1/2)) = 1/2 := by
    rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hn.ne'),one_mul]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv] at t
  have pos : (1/2:ℝ) ≤ ‖(n:ℝ)⁻¹ • ∑ a : Fin n, phaseExp ((a.val:ℝ)*x)‖ :=
    (show (1/2:ℝ) ≤ (((n:ℝ)⁻¹) • ∑ a : Fin n, phaseExp ((a.val:ℝ)*x)).re by
      simpa only [Complex.smul_re,Complex.re_sum,smul_eq_mul] using t).trans (Complex.re_le_norm _)
  exact (show (1/4:ℝ) = (1/2)^2 by norm_num).trans_le
    (pow_le_pow_left₀ (by norm_num) pos 2)

theorem fejer_expansion (n : ℕ) (x : ℝ) :
    (fejer n x:ℂ) = ((n:ℂ)⁻¹)^2 *
      ∑ a : Fin n, ∑ b : Fin n, phaseExp (((a.val:ℝ)-b.val)*x) := by
  rw [fejer,Complex.ofReal_pow,← Complex.mul_conj']
  simp only [phaseAverage,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    map_mul,map_inv₀,Complex.conj_natCast,map_sum,sub_mul,phaseExp_sub]
  rw [sq,mul_mul_mul_comm,mul_sum]
  congr 1
  simp_rw [sum_mul]
  exact sum_comm

theorem fejer_zero {n : ℕ} (hn : 0 < n) : fejer n 0 = 1 := by
  have ne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [fejer,phaseAverage,Complex.real_smul,ne]
