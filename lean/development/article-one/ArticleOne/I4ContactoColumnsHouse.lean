import ArticleOne.I4ContactoPrefixHouse
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {L : IntermediateField ℚ K} [NumberField L]

def ScalarHouse (L : IntermediateField ℚ K) (c : K) (B : ℝ) :=
  ∃ x : L, (x:K) = c ∧ IsIntegral ℤ x ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B

variable {a b : K} {A B : ℝ}
lemma ScalarHouse.mul (x : ScalarHouse L a A) (y : ScalarHouse L b B) (p : 0 ≤ A) :
    ScalarHouse L (a*b) (A*B) := by
  obtain ⟨u,rfl,i,h⟩ := x
  obtain ⟨v,rfl,j,k⟩ := y
  refine ⟨u*v,rfl,i.mul j,?_⟩
  intro σ
  rw [map_mul,norm_mul]
  exact mul_le_mul (h σ) (k σ) (norm_nonneg _) p

lemma ScalarHouse.pow (x : ScalarHouse L a A) (n : ℕ) :
    ScalarHouse L (a^n) (A^n) := by
  obtain ⟨u,rfl,i,h⟩ := x
  refine ⟨u^n,by simp,i.pow _,?_⟩
  intro σ
  rw [map_pow,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h σ) _

lemma ScalarHouse.sub (x : ScalarHouse L a A) (y : ScalarHouse L b B) :
    ScalarHouse L (a-b) (A+B) := by
  obtain ⟨u,rfl,i,h⟩ := x
  obtain ⟨v,rfl,j,k⟩ := y
  refine ⟨u-v,rfl,i.sub j,?_⟩
  intro σ
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h σ) (k σ))

lemma scalarNat {n : ℕ} (h : (n:ℝ) ≤ A) : ScalarHouse L (n:K) A := by
  refine ⟨n,?_,isIntegral_natCast _,?_⟩
  · exact map_natCast L.val n
  intro σ
  rw [map_natCast,Complex.norm_natCast]
  exact h

lemma houseStep {P : MvPolynomial I K} (h : IntegralHouse L P A) (i : I)
    (x : ScalarHouse L a B) (y : ScalarHouse L (a*b) B) (pa : 0 ≤ A) (pb : 0 ≤ B) :
    IntegralHouse L (C a * (P*(X i-C b))) (A*(2*B)) := by
  intro j
  rw [show C a * (P*(X i-C b)) = (C a * P)*X i - C (a*b)*P by rw [map_mul]; ring,
    coeff_sub,coeff_mul_X',coeff_C_mul,coeff_C_mul]
  have u : ScalarHouse L (a*P.coeff j*b) (A*B) := by
    rw [mul_right_comm,mul_comm A]
    exact y.mul (h j) pb
  have v : ScalarHouse L (a*b*P.coeff j) (A*B) := by rw [mul_right_comm]; exact u
  rw [show A*(2*B)=A*B+A*B by ring]
  refine ScalarHouse.sub ?_ v
  split
  · rw [mul_comm A]
    exact x.mul (h _) pb
  · exact ⟨0,rfl,isIntegral_zero,by simp [mul_nonneg pa pb]⟩
