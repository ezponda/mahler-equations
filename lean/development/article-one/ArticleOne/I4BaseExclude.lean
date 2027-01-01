import ArticleOne.I4BaseContact
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K] {a : ℕ} {m d : ℕ → ℕ}
    {ι : ℕ → Type} [∀ H, Fintype (ι H)] [∀ H, DecidableEq (ι H)]

theorem avoidCleared (grow : Tendsto m atTop atTop) (dp : Subpower m d) (ha : 0 < a)
    (M : ∀ H, Matrix (ι H) (ι H) (Away K a)) (L : ℕ → ℝ)
    (rank : Subpower m (fun H => Fintype.card (ι H))) (small : Tiny m L) (pos : ∀ H, 0 ≤ L H)
    (w : ∀ H, Cleared a (M H) (L H)) (nz : ∀ᶠ H in atTop, (M H).det ≠ 0) :
    ∃ p : ℕ → ℕ, Subpower m p ∧ ∀ᶠ H in atTop, (p H).Prime ∧ d H < p H ∧
      ¬ p H ∣ a ∧ ¬ p H ∣ (Algebra.norm ℤ (w H).A.det).natAbs ∧
      Nonempty (Residual K a (p H) (M H).det) := by
  let r := fun H => (Fintype.card (ι H):ℝ)
  let E := fun H => avoid a (w H).A.det
  have rt : Tiny m r := rank
  have bt : Tiny m (fun H => log a + nEmb K*(r H*(r H+L H))) :=
    (tinyConst grow (log a)).add ((tinyConst grow (nEmb K)).mul
      (rt.mul (rt.add small grow) grow (fun H => add_nonneg (Nat.cast_nonneg _) (pos H)))
      grow (fun H => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (pos H)))) grow
  have ep : LogSmall m E := by
    intro ε h
    filter_upwards [bt ε h,nz] with H l b
    exact ((w H).logBound ha b).trans l
  obtain ⟨s,t⟩ := smallPrime grow dp ep (nz.mono (fun H z => (w H).positive ha z))
  refine ⟨_,s,?_⟩
  filter_upwards [t] with H h
  exact ⟨h.1,h.2.1,fun v => h.2.2 (dvd_mul_of_dvd_left v _),
    fun v => h.2.2 (dvd_mul_of_dvd_right v _),(w H).survive h.1 h.2.2⟩

end I4Base.Reduction
