import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaResidual
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI MvPowerSeries
open scoped Classical
variable {S : Alphabet} {F ι : Type} [Field F] [Fintype ι]
  {m d : ℕ} {U M : ℝ} {B : ι → MvPowerSeries S F}

theorem SectionBasis.cut_eq (P : SectionBasis B m d) (hs : PrimeSet S)
    (hm : 0 ≤ M) (hM : ∀ i, Real.log (primes S i) ≤ M)
    (small : (cost S m d : ℝ)*M < U) (n : ℕ) (i : ι) :
    cut B U n i = ∑ j, P.J i j * cut (sections m P.res (B ∘ P.src)) U n j := by
  by_cases h : ∃ a, index S a = n ∧ U ≤ weight (primes S) a
  · obtain ⟨a,rfl,ha⟩ := h
    rw [cut_at hs _ a ha,cut_at hs _ a ha]
    have zero : (P.P i).coeff a = 0 := by
      by_contra nz
      apply ha.not_gt
      have deg := (polySize (P.P i) nz).trans (P.deg i)
      calc
        _ ≤ ∑ j, (a j : ℝ)*M := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hM j) (by positivity)
        _ = (size a : ℝ)*M := by simp [size,Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast deg) hm
        _ < _ := small
    dsimp only
    rw [P.eq i,map_add,MvPolynomial.coeff_coe,zero,add_zero,map_sum]
    simp
  · simp [cut,h]

theorem SectionBasis.series_eq (P : SectionBasis B m d) (hs : PrimeSet S)
    (hm : 0 ≤ M) (hM : ∀ i, Real.log (primes S i) ≤ M)
    (small : (cost S m d : ℝ)*M < U) (τ : F →+* ℂ) (i : ι) :
    genuine B U τ i =
      ∑ j, τ (P.J i j) • genuine (sections m P.res (B ∘ P.src)) U τ j := by
  apply PowerSeries.ext
  intro n
  simp [genuine,P.cut_eq hs hm hM small,smul_eq_mul]
open Filter Real
theorem Scheme.cutSmall {p₀ : ℕ} (s : Scheme S p₀) (d : ℕ) (M : ℝ) :
    ∀ᶠ H in atTop, (cost S (s.m H) d : ℝ)*M < lowerCut H (s.m H) := by
  filter_upwards [s.costSmall d (1/8) (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp s.grow).eventually (eventually_ge_atTop M),
    s.grow.eventually (eventually_ge_atTop 1),s.below (by norm_num : (1:ℝ)/4 < 1/2)]
    with H hc hm h1 h4
  have pos : 0 < (s.m H : ℝ) := by linarith
  have le : (cost S (s.m H) d : ℝ)*M ≤ (s.m H : ℝ)^(1/4 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) ?_
    change _ * ((s.m H : ℝ)^(1/8 : ℝ)) ≤ _
    apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← Real.rpow_add pos]
    norm_num
  have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/10 ≤ 1/4)
  unfold lowerCut
  linarith [Real.rpow_pos_of_pos pos (1/4 : ℝ)]
end I4Dispersa
