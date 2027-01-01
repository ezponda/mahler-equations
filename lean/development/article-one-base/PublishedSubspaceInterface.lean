import EffectiveSubspaceAdapter

/-! The released effective statement expressed with Mathlib number-field
objects, and its specialization to the reciprocal article. -/
namespace ArticleI.Manuscript
open Finset NumberField Matrix
open scoped BigOperators

noncomputable def effectiveSubspaceHeight {F : Type} [Field F] [NumberField F]
    {r : ℕ} (x : Fin r → F) : ℝ :=
  Real.log ((∏ w : InfinitePlace F, (⨆ i : Fin r, w (x i))^w.mult) *
    ∏ᶠ v : FinitePlace F, ⨆ i : Fin r, v (x i)) / (Module.finrank ℚ F : ℝ)

noncomputable def effectiveSubspaceProduct {F : Type} [Field F] [NumberField F]
    {r R : ℕ} (L : Fin R → Fin r → F)
    (T : Finset (FinitePlace F)) (a : InfinitePlace F → Fin r → Fin R)
    (b : FinitePlace F → Fin r → Fin R) (x : Fin r → F) : ℝ :=
  (∏ w : InfinitePlace F, ∏ i : Fin r, (w (L (a w i) ⬝ᵥ x) / (⨆ j, w (x j))) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin r, v (L (b v i) ⬝ᵥ x) / (⨆ j, v (x j))

def effectiveSubspaceNumberBound (r R d t : ℕ) : ℕ :=
  2 ^ ((16 * (r + R + 1)) ^ (3 * r + 70) *
    ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

noncomputable def effectiveSubspaceListHeight {F : Type} [Field F] [NumberField F]
    {r R : ℕ} (L : Fin R → Fin r → F) : ℝ :=
  ⨆ j, effectiveSubspaceHeight (Fin.cons 1 (L j))

/-- The published signature, before setting the number field to ℚ. -/
def PublishedEffectiveSubspaceTheorem : Prop :=
  ∀ (r R t : ℕ) (F : Type) [Field F] [NumberField F]
    (L : Fin R → Fin r → F) (T : Finset (FinitePlace F))
    (a : InfinitePlace F → Fin r → Fin R) (b : FinitePlace F → Fin r → Fin R),
    2 ≤ r →
    ((∀ w, LinearIndependent F (fun i => L (a w i))) ∧
      (∀ v ∈ T, LinearIndependent F (fun i => L (b v i)))) →
    ∀ x : Fin r → F, x ≠ 0 →
    effectiveSubspaceProduct L T a b x ≤ Real.exp
      (-((r : ℝ) + 1 / ((t : ℝ) + 1)) * (Module.finrank ℚ F : ℝ) * effectiveSubspaceHeight x) →
    (effectiveSubspaceNumberBound r R (Module.finrank ℚ F) t : ℝ) *
      (1 + effectiveSubspaceListHeight L + Real.log |(discr F : ℝ)| +
        ∑ v ∈ T, Real.log v.maximalIdeal.asIdeal.absNorm) < effectiveSubspaceHeight x →
    ∃ y : Fin r → F, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
      effectiveSubspaceHeight y ≤
        (4 : ℝ)^r * ((r : ℝ) + 1)^2 * (1 + effectiveSubspaceListHeight L)

theorem effectiveSubspaceHeight_rat {r : ℕ} {x : Fin r → ℚ} (hx : x ≠ 0) :
    effectiveSubspaceHeight x = Height.logHeight x := by
  rw [effectiveSubspaceHeight, Module.finrank_self, Nat.cast_one, div_one,
    ← NumberField.mulHeight_eq hx, ← Height.logHeight_eq_log_mulHeight]

theorem effectiveSubspaceListHeight_rat {r R : ℕ} (L : Fin R → Fin r → ℚ) :
    effectiveSubspaceListHeight L = effectiveRationalListHeight L := by
  unfold effectiveSubspaceListHeight effectiveRationalListHeight
  congr 1
  funext j
  apply effectiveSubspaceHeight_rat
  intro eq
  have first := congrFun eq 0
  exact one_ne_zero first

theorem overRationalsOfPublishedEffectiveSubspace (external : PublishedEffectiveSubspaceTheorem) :
    EffectiveRationalPrimePlaceTheorem := by
  intro r R t L T a b hr ha hb x hx small large
  obtain ⟨y, hy, dot, bound⟩ := external r R t ℚ L T a b hr ⟨ha, hb⟩ x hx
    (by simpa only [Module.finrank_self, Nat.cast_one, mul_one, effectiveSubspaceHeight_rat hx,
      effectiveSubspaceProduct, effectiveRationalLeftHandSide] using small)
    (by simpa only [Module.finrank_self, effectiveSubspaceListHeight_rat,
      effectiveSubspaceHeight_rat hx, effectiveSubspaceNumberBound, effectiveRationalSingleBound]
      using large)
  exact ⟨y, hy, dot, by simpa only [effectiveSubspaceHeight_rat hy,
    effectiveSubspaceListHeight_rat] using bound⟩

theorem reciprocalOfPublishedEffectiveSubspace
    (external : PublishedEffectiveSubspaceTheorem)
    (specialize : ConstantRaySpecialization) (purity : ConstantRayPurity) :
    ArticleI.Reciprocal :=
  reciprocalOfEffectiveRationalPrimePlaces
    (overRationalsOfPublishedEffectiveSubspace external) specialize purity

end ArticleI.Manuscript
