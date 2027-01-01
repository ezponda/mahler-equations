import ArticleOne.I4BaseCleared
noncomputable section
namespace I4Base.Reduction
open NumberField Real Filter I4Dispersa ArticleI
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K] {a : ℕ} {m d : ℕ → ℕ}
    {ι : ℕ → Type} [∀ H, Fintype (ι H)] [∀ H, DecidableEq (ι H)]

theorem survival (grow : Tendsto m atTop atTop) (dp : Subpower m d) (ha : 0 < a)
    (M : ∀ H, Matrix (ι H) (ι H) (Away K a)) (L : ℕ → ℝ)
    (rank : Subpower m (fun H => Fintype.card (ι H))) (small : Tiny m L) (pos : ∀ H, 0 ≤ L H)
    (w : ∀ᶠ H in atTop, (M H).det ≠ 0 ∧ Nonempty (Cleared a (M H) (L H))) :
    ∃ p : ℕ → ℕ, Subpower m p ∧ ∀ᶠ H in atTop, (p H).Prime ∧ d H < p H ∧
      ¬ p H ∣ a ∧ Nonempty (Residual K a (p H) (M H).det) := by
  let r := fun H => (Fintype.card (ι H):ℝ)
  let bound := fun H => log a + nEmb K*(r H*(r H+L H))
  have rt : Tiny m r := rank
  have bt : Tiny m bound := (tinyConst grow (log a)).add ((tinyConst grow (nEmb K)).mul
    (rt.mul (rt.add small grow) grow (fun H => add_nonneg (Nat.cast_nonneg _) (pos H)))
    grow (fun H => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (pos H)))) grow
  let ok (H E : ℕ) := 0 < E ∧ log E ≤ bound H ∧
    ∀ q : ℕ, q.Prime → ¬ q ∣ E → ¬ q ∣ a ∧ Nonempty (Residual K a q (M H).det)
  have ex (H) : ∃ E, ((M H).det ≠ 0 ∧ Nonempty (Cleared a (M H) (L H))) → ok H E := by
    by_cases h : (M H).det ≠ 0 ∧ Nonempty (Cleared a (M H) (L H))
    · obtain ⟨nz,⟨t⟩⟩ := h
      exact ⟨avoid a t.A.det,fun _ => ⟨t.positive ha nz,t.logBound ha nz,fun _ hp ne =>
        ⟨fun u => ne (dvd_mul_of_dvd_left u _),t.survive hp ne⟩⟩⟩
    exact ⟨1,fun t => (h t).elim⟩
  choose E e using ex
  have v := w.mono (fun H h => e H h)
  have ep : LogSmall m E := by
    intro ε h
    filter_upwards [bt ε h,v] with H l b
    exact b.2.1.trans l
  obtain ⟨s,t⟩ := smallPrime grow dp ep (v.mono (fun _ z => z.1))
  refine ⟨_,s,?_⟩
  filter_upwards [v,t] with H b h
  exact ⟨h.1,h.2.1,b.2.2 _ h.1 h.2.2⟩
end I4Base.Reduction
