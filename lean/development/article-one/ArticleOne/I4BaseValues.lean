import ArticleOne.I4BaseSplit
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {m d : ℕ}

theorem Model.identity (w : Model B) (hs : PrimeSet S) (P : SectionBasis B m d)
    {U M : ℝ} (hm : 0 ≤ M) (hM : ∀ i, Real.log (primes S i) ≤ M)
    (small : (cost S m d : ℝ)*M < U)
    (τ : K →+* ℂ) (α : K) (inside : ‖τ α‖ < 1) (β : J → K) (i : J) :
    xi B τ α β i = τ (shift B U α β i) +
      ∑ j, τ (P.J i j) * value (cols P) U τ α j := by
  obtain ⟨_,_,a⟩ := w.uniform hs τ α inside
  rw [w.split hs U τ α inside]
  congr 1
  have t (n : ℕ) : term B U τ α i n =
      ∑ j, τ (P.J i j) * term (cols P) U τ α j n := by
    unfold term cols
    rw [P.cut_eq hs hm hM small,map_sum,sum_mul]
    simp [map_mul,mul_assoc]
  unfold value
  simp_rw [t,← tsum_mul_left]
  exact Summable.tsum_finsetSum (fun j _ => (a P U j).1.of_norm.mul_left _)

theorem Model.absIndex (w : Model B) (hs : PrimeSet S) (τ : K →+* ℂ) (α : K)
    (inside : ‖τ α‖ < 1) (i : J) :
    Summable (fun x => ‖τ (coeff x (B i)) * τ α ^ index S x‖) := by
  simpa only [Function.comp_def,atIndex hs] using
    (w.absolute hs τ α inside 0 i).comp_injective (indexInj hs)
end I4Base.Reduction
