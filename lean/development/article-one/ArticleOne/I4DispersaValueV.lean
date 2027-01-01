import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaExactCuts
import ArticleOne.I4BaseThrough
import ArticleOne.I4BaseCuts
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

open I4Base.Reduction
variable {H m D : ℕ} [NeZero m] {α : K} {C : ℝ}

open ArticleI Asymptotics Filter
variable {S : Alphabet} {p₀ : ℕ}

variable {ι : Type} [Fintype ι] {B : ι → MvPowerSeries S K}

theorem valBound {V : MvPolynomial (Fin R) K} {L G : ℝ} (t : V.totalDegree ≤ d)
    (b : PolyHouse V L) (τ : K →+* ℂ) (y : Fin R → ℂ) (g : ∀ j, ‖y j‖ ≤ G) :
    ‖eval₂Hom τ y V‖ ≤ exp (L+d*log (max 1 G)+log ((M R d:ℝ)+1)) := by
  have p : 1 ≤ max 1 G := le_max_left _ _
  rw [← polyRec V t,poly,map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Mon R d, exp L * (max 1 G)^d)
  · apply sum_le_sum
    intro i _
    rw [eval₂Hom_monomial,norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (exp_pos _).le
    · obtain ⟨x,e,h⟩ := b i.val
      rw [← e]
      exact h (RingHom.equivRatAlgHom K ℂ τ)
    · rw [Finsupp.prod,norm_prod]
      apply le_trans (b:=∏ j ∈ i.val.support, (max 1 G)^(i.val j))
      · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((g j).trans (le_max_right _ _)) _
      · rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ p i.property
  · rw [sum_const,card_univ,cardMon,nsmul_eq_mul,Real.exp_add,Real.exp_add,
      Real.exp_nat_mul,Real.exp_log (by linarith : 0 < max 1 G),Real.exp_log (by positivity)]
    nlinarith [mul_nonneg (exp_pos L).le (pow_nonneg (by linarith : 0 ≤ max 1 G) d)]

theorem valSmall (s : Scheme S p₀) (t u : ℕ) {A : ℝ} (a : 0 ≤ A) (b G : ℝ) :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun H => (H:ℝ)) ∧ ∀ H R,
      R ≤ t * I4Base.Moduli.period (s.m H) ^ S.card →
      ∀ (V : MvPolynomial (Fin R) K) (L : ℝ),
      V.totalDegree ≤ degree A u R → PolyHouse V (L+b) →
      ∀ (τ : K →+* ℂ) (y : Fin R → ℂ), (∀ j, ‖y j‖ ≤ G) →
        ‖eval₂Hom τ y V‖ ≤ exp (L+f H) := by
  obtain ⟨f,o,h⟩ := upperM s t u a
  have q := (tinyLittle s (beforeSmall s t a u) (fun _ => Nat.cast_nonneg _)).const_mul_left
    (log (max 1 G))
  have c := tinyLittle s (tinyConst (growNat s) |b|) (fun _ => abs_nonneg _)
  refine ⟨_,(c.add q).add o,?_⟩
  intro H R r V L de p τ y g
  apply (valBound de p τ y g).trans
  apply exp_le_exp.mpr
  have l : degree A u R ≤ before S t A u (s.m H) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) (by positivity))
  have z := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l : (degree A u R:ℝ) ≤ _)
    (log_nonneg (le_max_left (1:ℝ) G))
  linarith [le_abs_self b,h H R r]
end Boxes
end I4Dispersa
