import ArticleOne.I4BaseDenominator
import ArticleOne.I4BaseModuli
noncomputable section
namespace I4Base.Norm
open ArticleI Finset Filter Real Moduli
open scoped Classical
variable {S : Alphabet} {p m : ℕ} {M ε : ℝ}

def costBound (S : Alphabet) (b d : ℕ) := b^S.card * max 1 d

theorem costPos (S : Alphabet) {b : ℕ} (h : 0 < b) (d : ℕ) : 1 ≤ costBound S b d := by
  unfold costBound
  exact Nat.mul_pos (pow_pos h _) (le_max_left (1:ℕ) d)

theorem scale (hs : PrimeSet S) (hp : p.Prime) (out : p ∉ S) (d : ℕ) :
    ∃ f : ℝ → ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in atTop,
      Good S p X (δ/8) (f X) ∧
      (costBound S (period (f X)) d : ℝ) ≤ (f X:ℝ)^(δ/8) := by
  obtain ⟨f,g,_⟩ := uniform hs hp out
  refine ⟨f,fun δ hδ => ?_⟩
  let e := (δ/8)/((S.card:ℝ)+1)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [g (δ/8) (by positivity),g e he,eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (↑(max 1 d):ℝ))] with X a c hx t
  refine ⟨a,?_⟩
  have pos := hx.trans_le a.lower
  have w : (↑(max 1 d):ℝ) ≤ (f X:ℝ)^e :=
    t.trans (Real.rpow_le_rpow hx.le a.lower he.le)
  unfold costBound
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) c.small S.card)
    w (Nat.cast_nonneg _) (by positivity))
  rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
  have eq : e * S.card + e = δ/8 := by unfold e; field_simp
  rw [eq]
end I4Base.Norm
