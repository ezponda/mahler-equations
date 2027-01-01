import WindowNearSize
import WindowHeightMargins

/-! All near shifts can be indexed before reading any multiplier.
Their combined degree is strictly below every regular target in
the interpolation grid at a common large scale. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

theorem windowNearShiftRoom (S : Alphabet) (hs : PrimeSet S) (B : ℕ) (δ ρ : ℝ)
    (δp : 0 < δ) (margin : (((S.card-1:ℕ):ℝ)*δ) < ρ) :
    ∀ᶠ L : ℝ in atTop, ∀ (a : S →₀ ℕ) (u : ℕ), L^ρ ≤ (u:ℝ) →
      ∀ (T : Finset S) (e : S → ℕ), (∀ p ∈ T, 0 < a p ∧ e p ≤ B) →
        ∑ p ∈ T, e p * nearWindowBox S a p (windowPadding S L δ) < u*index S a := by
  let C := (S.card:ℝ)*(B:ℝ)*(∏ q : S, (q.val:ℝ))
  filter_upwards [windowPowerMargin C (((S.card-1:ℕ):ℝ)*δ) ρ margin] with L valid
  intro a u bound T e data
  let Q : ℝ := index S a
  let gain := L^(((S.card-1:ℕ):ℝ)*δ)
  let A := ∏ q : S, (q.val:ℝ)
  have Qp : 0 < Q := Nat.cast_pos.mpr (indexPos hs a)
  have gainNonneg : 0 ≤ gain := Real.rpow_nonneg (zero_lt_one.trans valid.1).le _
  have An : 0 ≤ A := Finset.prod_nonneg (fun _ _ => by positivity)
  have cap (p : S) (hp : p ∈ T) : (e p:ℝ)*nearWindowBox S a p (windowPadding S L δ) ≤ B*(Q*(A*gain)) := by
    exact mul_le_mul (by exact_mod_cast (data p hp).2)
      (windowNearBox_powerBounds S hs L δ valid.1 δp a p (data p hp).1).2 (by positivity) (by positivity)
  have sum : (∑ p ∈ T, (e p:ℝ) * nearWindowBox S a p (windowPadding S L δ)) ≤ Q*(C*gain) := by
    calc
      _ ≤ ∑ _p ∈ T, (B:ℝ)*(Q*(A*gain)) := sum_le_sum cap
      _ = (T.card:ℝ)*((B:ℝ)*(Q*(A*gain))) := by simp [nsmul_eq_mul]
      _ ≤ (S.card:ℝ)*((B:ℝ)*(Q*(A*gain))) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg Qp.le (mul_nonneg An gainNonneg)))
        exact_mod_cast (show T.card ≤ S.card by simpa using card_le_univ T)
      _ = _ := by dsimp [C,A]; ring
  have strict := sum.trans_lt (mul_lt_mul_of_pos_left (valid.2.trans_le bound) Qp)
  rw [mul_comm Q] at strict
  dsimp only [Q] at strict
  exact_mod_cast strict

end ArticleI.Manuscript
