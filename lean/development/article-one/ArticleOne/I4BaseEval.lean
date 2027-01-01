import ArticleOne.I4BaseBound
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {m d : ℕ}

def term (B : J → MvPowerSeries S K) (U : ℝ) (τ : K →+* ℂ) (α : K) (i : J) (n : ℕ) :=
  τ (cut B U n i) * τ α ^ n
def value (B : J → MvPowerSeries S K) (U : ℝ) (τ : K →+* ℂ) (α : K) (i : J) :=
  ∑' n, term B U τ α i n

theorem Model.absolute (w : Model B) (hs : PrimeSet S) (τ : K →+* ℂ) (α : K)
    (inside : ‖τ α‖ < 1) (U : ℝ) (i : J) :
    Summable (fun n => ‖term B U τ α i n‖) := by
  obtain ⟨C,k,c,t⟩ := w.growth hs
  have sm := (summable_pow_mul_geometric_of_norm_lt_one k
    (r := ‖τ α‖) (by simpa using inside)).mul_left C
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ sm
  intro n
  unfold term
  rw [norm_mul,norm_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases e : ∃ a, index S a = n ∧ U ≤ weight (primes S) a
  · obtain ⟨x,rfl,hx⟩ := e
    rw [cut_at hs _ x hx]; exact t τ i x
  · simp [cut,e]; positivity

def cols (P : SectionBasis B m d) := sections m P.res (B ∘ P.src)

theorem dominates (hs : PrimeSet S) (P : SectionBasis B m d) (U : ℝ) (τ : K →+* ℂ) (α : K) (j : Fin P.R)
    (n : ℕ) : ‖term (cols P) U τ α j n‖ ≤ ‖term B 0 τ α (P.src j) n‖ := by
  unfold term cut
  by_cases h : ∃ a, index S a = n ∧ U ≤ weight (primes S) a
  · rw [if_pos h]
    obtain ⟨x,hx,_⟩ := h
    by_cases v : ∃ a, index S a = n ∧ 0 ≤ weight (primes S) a
    · rw [if_pos v]
      simp only [cols,sections,part,Function.comp_apply,coeff_apply]
      split <;> simp <;> positivity
    · exact False.elim (v ⟨x,hx,nonnegWeight hs x⟩)
  · rw [if_neg h]; simp; positivity

theorem Model.uniform (w : Model B) (hs : PrimeSet S) (τ : K →+* ℂ) (α : K)
    (inside : ‖τ α‖ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {m d} (P : SectionBasis B m d) (U : ℝ) (j : Fin P.R),
      Summable (fun n => ‖term (cols P) U τ α j n‖) ∧ ‖value (cols P) U τ α j‖ ≤ C := by
  let f := fun i => ∑' n, ‖term B 0 τ α i n‖
  have l (i) : 0 ≤ f i := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨∑ i, f i,sum_nonneg (fun i _ => l i),fun P U j => ?_⟩
  have a := w.absolute hs τ α inside 0 (P.src j)
  have b := dominates hs P U τ α j
  have z := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b a
  exact ⟨z,(norm_tsum_le_tsum_norm z).trans ((z.tsum_le_tsum b a).trans
    (single_le_sum (f := f) (fun i _ => l i) (mem_univ _)))⟩
end I4Base.Reduction
