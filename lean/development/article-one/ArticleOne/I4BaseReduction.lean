import ArticleOne.I4BaseBand
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {a : ℕ} {S : Alphabet}
    {m d b : ℕ → ℕ} {ι : ℕ → Type} [∀ H, Fintype (ι H)] [∀ H, DecidableEq (ι H)]

theorem minorPrime (grow : Tendsto m atTop atTop) (dp : Subpower m d) (bp : Subpower m b)
    (rank : Subpower m (fun H => Fintype.card (ι H)))
    (ha : 0 < a) (D : MvPolynomial S (Away K a)) (hd : D.coeff 0 = 1)
    (F : J → MvPowerSeries S (Away K a))
    (h : ∀ i, ∃ N : MvPolynomial S (Away K a), (D : MvPowerSeries S (Away K a))*F i = N)
    (col : ∀ H, ι H → J) (r : ∀ H, ι H → ZMod (m H)) (row : ∀ H, ι H → (S →₀ ℕ))
    (hi : ∀ᶠ H in atTop, ∀ i, size (row H i) ≤ 2*b H)
    (nz : ∀ᶠ H in atTop, (minor (sections (m H) (r H) (fun i => F (col H i))) (row H)).det ≠ 0) :
    ∃ p : ℕ → ℕ, Subpower m p ∧ ∀ᶠ H in atTop, (p H).Prime ∧ d H < p H ∧
      ¬ p H ∣ a ∧ Nonempty (Residual K a (p H)
        (minor (sections (m H) (r H) (fun i => F (col H i))) (row H)).det) := by
  obtain ⟨u,C,cp,t⟩ := presentation ha D hd F h
  let L := fun H => ((2*b H+1:ℕ):ℝ)*log C
  have x : Tiny m (fun H => (b H:ℝ)) := bp
  have l : Tiny m L := by
    have q := ((tinyConst grow 2).mul x grow (fun _ => Nat.cast_nonneg _)).add (tinyConst grow 1) grow
    simpa [L] using q.mul (tinyConst grow (log C)) grow (fun _ => log_nonneg cp)
  apply survival grow dp ha (fun H =>
    minor (sections (m H) (r H) (fun i => F (col H i))) (row H)) L rank l
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg cp))
  filter_upwards [hi,nz] with H aH e
  exact ⟨e,band ha cp F t (col H) (r H) (row H) aH⟩
end I4Base.Reduction
