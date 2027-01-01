import WindowFilterTaylorBounds
import WindowCommonScales

/-! Uniform cost of the filtered series and the once-extracted
constant. The mass bound is fixed before the choice of a row tuple. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I X Y : Type} [Fintype I] {G : ℕ}
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ}

theorem windowFilterCosts {Ts : Alphabet} (sol : ∀ j, SolutionOn Ts (g j)) (M : ℕ) (Mpos : 1 ≤ M) :
    ∃ r : ℕ, ∀ {a : I → S →₀ ℕ} {L ρ δ mesh : ℝ} {F B f k w stride : ℕ}
      {regular : Finset I} (b : SignedSampleGrid a L ρ δ mesh G F B f k w stride M regular e P₀),
      2 ≤ w → TaylorBound (filtered g P₀ b.W) ((w:ℝ)^r) r ∧ ‖embed (b.W.coeff 0)‖ ≤ (w:ℝ)^r := by
  let NP := Fintype.card (WindowBoxTag S G I)
  obtain ⟨C,c0,kP,bP⟩ := polynomialTaylorBound sol (MvPolynomial.map (algebraMap ℚ K) P₀)
  let M' := (M:ℝ)^NP
  obtain ⟨r,h⟩ := pow_unbounded_of_one_lt (M'*(C+1)) (by norm_num : (1:ℝ) < 2)
  let r' := max r (NP+kP+1)
  refine ⟨r',?_⟩
  intro a L ρ δ mesh F B f k w stride regular b hw
  have one : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have size : M'*(C+1) ≤ (w:ℝ)^r' := (h.le.trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast hw) r)).trans
      (pow_le_pow_right₀ one (le_max_left _ _))
  have filter : TaylorBound (b.W : Series) M' NP := by
    rw [b.W_eq]
    exact combinedFilterTaylorBound _ _ _ M NP Mpos (card_le_univ _) b.cover.positive b.mass
  have pos : 0 ≤ M' := by positivity
  refine ⟨?_,?_⟩
  · exact TaylorBound.raise (filter.mul bP pos c0)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) pos).trans size)
      (le_max_right _ _) (by positivity)
  · have atZero := filter 0
    simp only [component,Polynomial.coeff_coe,Nat.cast_zero,zero_add,one_pow,mul_one] at atZero
    exact atZero.trans ((le_mul_of_one_le_right pos (by linarith)).trans size)

end ArticleI.Manuscript.WindowRawArrays
