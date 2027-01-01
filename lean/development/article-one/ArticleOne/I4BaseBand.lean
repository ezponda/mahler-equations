import ArticleOne.I4BasePresentation
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K ι J : Type} [Field K] [NumberField K] {a m b : ℕ} {S : Alphabet}
    [Fintype ι] [DecidableEq ι]

theorem band (ha : 0 < a) {u : ℕ} {C : ℝ} (cp : 1 ≤ C)
    (F : J → MvPowerSeries S (Away K a))
    (h : ∀ i n t, size t < n → Cover (((a:Away K a)^u)^n * coeff t (F i)) (C^n))
    (col : ι → J) (r : ι → ZMod m) (row : ι → (S →₀ ℕ)) (hi : ∀ i, size (row i) ≤ 2*b) :
    Nonempty (Cleared a (minor (sections m r (fun i => F (col i))) row)
      (((2*b+1:ℕ):ℝ)*log C)) := by
  let c := ((a:Away K a)^u)^(2*b+1)
  let M := minor (sections m r (fun i => F (col i))) row
  have t (i j : ι) : Cover (c*M i j) (C^(2*b+1)) := by
    change Cover (c * (if (index S (row i) : ZMod m) = r j then coeff (row i) (F (col j)) else 0)) _
    split
    · exact h _ _ _ (Nat.lt_succ_of_le (hi i))
    · rw [mul_zero]; exact coverZero (pow_nonneg (zero_le_one.trans cp) _)
  unfold Cover at t
  choose A lift e using t
  have unit : IsUnit (a:Away K a) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Away K a) (a:𝓞 K)
  refine ⟨⟨Matrix.of A,c,(unit.pow u).pow _,lift,fun τ i j => ?_⟩⟩
  rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le cp)]
  exact e i j τ
end I4Base.Reduction
