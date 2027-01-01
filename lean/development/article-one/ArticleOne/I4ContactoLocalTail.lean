import ArticleOne.I4ContactoAux
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F]

theorem localTail (c : ℕ → F) (z U : F) (w G : ℕ) {r B : ℝ} (pos : 0 < r)
    (norm : ‖z‖ = exp (-r)) (sum : HasSum (fun n => c n*z^n) U)
    (initial : ∀ i < w, c i = 0) (gap : ∀ j, 0 < j → j ≤ G → c (w+j) = 0)
    (growth : ∀ j, G < j → ‖c (w+j)‖ ≤ exp (B+r/2*j)) :
    ∃ t, U = z^w*(c w+t) ∧
      ‖t‖ ≤ exp (B-r/2*G) * (1-exp (-(r/2)))⁻¹ := by
  let k := w+G+1
  have first : ∑ i ∈ range k, c i*z^i = c w*z^w := by
    rw [sum_eq_single w]
    · intro i hi ne
      have l := mem_range.mp hi
      have a : c i = 0 := by
        by_cases b : i < w
        · exact initial i b
        have h := gap (i-w) (by omega) (by unfold k at l; omega)
        rwa [Nat.add_sub_of_le (by omega : w ≤ i)] at h
      rw [a,zero_mul]
    · simp [k]
  have s := (hasSum_nat_add_iff' k).mpr sum
  rw [first] at s
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [norm]; positivity)
  have pn := pow_ne_zero w nz
  refine ⟨(U-c w*z^w)/z^w,by field_simp; ring,?_⟩
  apply (s.div_const (z^w)).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith : -(r/2)<0))).mul_left _)
  intro n
  let j := n+G+1
  rw [show n+k=w+j by unfold k j; omega,pow_add,norm_div,norm_mul,norm_mul,
    norm_pow,norm_pow,norm,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right (growth j (by unfold j; omega)) (by positivity))
  simp only [← exp_add,exp_le_exp]
  unfold j
  push_cast
  linarith
