import ArticleOne.I4BaseEval
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {m d : ℕ}

def shift (B : J → MvPowerSeries S K) (U : ℝ) (α : K) (β : J → K) (i : J) :=
  β i + ∑ n ∈ range ⌈exp U⌉₊, cut B 0 n i * α^n
def xi (B : J → MvPowerSeries S K) (τ : K →+* ℂ) (α : K) (β : J → K) (i : J) :=
  τ (β i) + ∑' x, τ (coeff x (B i)) * τ α ^ index S x

theorem atIndex (hs : PrimeSet S) (τ : K →+* ℂ) (α : K) (i : J) (x : S →₀ ℕ) :
    term B 0 τ α i (index S x) = τ (coeff x (B i)) * τ α ^ index S x := by
  rw [term,cut_at hs _ x (nonnegWeight hs x)]

theorem full (hs : PrimeSet S) (τ : K →+* ℂ) (α : K) (β : J → K) (i : J) :
    xi B τ α β i = τ (β i) + value B 0 τ α i := by
  unfold xi value
  simp_rw [← atIndex (B := B) hs τ α i]
  congr 1
  apply (indexInj hs).tsum_eq
  intro n h
  by_contra v
  have t : ¬∃ x, index S x = n ∧ 0 ≤ weight (primes S) x :=
    fun ⟨x,e,_⟩ => v ⟨x,e⟩
  exact h (by simp [term,cut,t])

theorem cutSplit (hs : PrimeSet S) (U : ℝ) (τ : K →+* ℂ) (α : K) (i : J) (n : ℕ) :
    term B 0 τ α i n - term B U τ α i n =
      if n < ⌈exp U⌉₊ then term B 0 τ α i n else 0 := by
  by_cases v : ∃ x, index S x = n
  · obtain ⟨x,rfl⟩ := v
    have e : index S x < ⌈exp U⌉₊ ↔ weight (primes S) x < U := by
      rw [Nat.lt_ceil,← logIndex hs,Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr (indexPos hs x))]
    by_cases h : U ≤ weight (primes S) x
    · rw [if_neg (mt e.mp (not_lt.mpr h)),term,term,cut_at hs _ x h,
        cut_at hs _ x (nonnegWeight hs x),sub_self]
    · have t : ¬∃ y, index S y = index S x ∧ U ≤ weight (primes S) y := by
        rintro ⟨y,f,b⟩; exact h ((indexInj hs f) ▸ b)
      rw [if_pos (e.mpr (lt_of_not_ge h))]
      have z : term B U τ α i (index S x) = 0 := by simp [term,cut,t]
      rw [z,sub_zero]
  · have t (r : ℝ) : ¬∃ x, index S x = n ∧ r ≤ weight (primes S) x :=
      fun ⟨x,e,_⟩ => v ⟨x,e⟩
    simp [term,cut,t]

theorem Model.split (w : Model B) (hs : PrimeSet S) (U : ℝ) (τ : K →+* ℂ) (α : K)
    (inside : ‖τ α‖ < 1) (β : J → K) (i : J) :
    xi B τ α β i = τ (shift B U α β i) + value B U τ α i := by
  have e := (w.absolute hs τ α inside 0 i).of_norm.tsum_sub
    (w.absolute hs τ α inside U i).of_norm
  simp_rw [cutSplit hs] at e
  rw [tsum_eq_sum (s := range ⌈exp U⌉₊) (by intro n h; simp [show ¬ n < ⌈exp U⌉₊ from mt mem_range.mpr h])] at e
  rw [sum_congr rfl (fun n h => if_pos (mem_range.mp h))] at e
  rw [full hs,shift,map_add,map_sum]
  simp only [map_mul,map_pow]
  unfold value
  unfold term at *
  rw [add_assoc,e,sub_add_cancel]
end I4Base.Reduction
