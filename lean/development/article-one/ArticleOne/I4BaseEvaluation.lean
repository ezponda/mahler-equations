import ArticleOne.I4BaseCuts
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] {S : Alphabet} {B : J → MvPowerSeries S K}

def headSet (hs : PrimeSet S) (U : ℝ) :=
  (range ⌈exp U⌉₊).preimage (index S) (indexInj hs).injOn

theorem memPrefix (hs : PrimeSet S) (U : ℝ) (x : S →₀ ℕ) :
    x ∈ headSet hs U ↔ log (index S x) < U := by
  rw [headSet,mem_preimage,mem_range,Nat.lt_ceil,Real.log_lt_iff_lt_exp
    (Nat.cast_pos.mpr (indexPos hs x))]

theorem shift_eq (hs : PrimeSet S) (U : ℝ) (α : K) (β : J → K) (i : J) :
    shift B U α β i = β i + ∑ x ∈ headSet hs U, coeff x (B i) * α ^ index S x := by
  unfold shift headSet
  rw [← sum_preimage (index S) _ (indexInj hs).injOn (fun n => cut B 0 n i * α^n)]
  · congr 1
    apply sum_congr rfl
    intro x _
    rw [cut_at hs _ x (nonnegWeight hs x)]
  · intro n _ h
    have e : ¬∃ x, index S x = n ∧ 0 ≤ weight (primes S) x :=
      fun ⟨x,a,_⟩ => h ⟨x,a⟩
    simp [cut,e]

theorem value_eq (hs : PrimeSet S) (U : ℝ) (τ : K →+* ℂ) (α : K) (i : J) :
    value B U τ α i = ∑' x, if U ≤ log (index S x) then
      τ (coeff x (B i)) * τ α ^ index S x else 0 := by
  have t : Function.support (term B U τ α i) ⊆ Set.range (index S) := by
    intro n h
    by_contra v
    have e : ¬∃ x, index S x = n ∧ U ≤ weight (primes S) x :=
      fun ⟨x,a,_⟩ => v ⟨x,a⟩
    exact h (by simp [term,cut,e])
  rw [value,← (indexInj hs).tsum_eq t]
  apply tsum_congr
  intro x
  rw [logIndex hs,term]
  split
  · rename_i h
    rw [cut_at hs _ x h]
  · rename_i h
    have e : ¬∃ y, index S y = index S x ∧ U ≤ weight (primes S) y := by
      rintro ⟨y,f,b⟩; exact h ((indexInj hs f) ▸ b)
    simp [cut,e]
end I4Base.Reduction
