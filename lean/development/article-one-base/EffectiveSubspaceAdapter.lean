import RationalSubspaceFrames
import RationalNumberFieldHeight
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! The rational specialization of the released effective subspace
theorem. The interface below gives the literal place and bound
formulas of the released statement, restricted to the number field ℚ. -/
namespace ArticleI.Manuscript
open Finset NumberField Matrix
open scoped BigOperators

noncomputable def effectiveRationalLeftHandSide {r R : ℕ} (L : Fin R → Fin r → ℚ)
    (T : Finset (FinitePlace ℚ)) (fI : InfinitePlace ℚ → Fin r → Fin R)
    (fF : FinitePlace ℚ → Fin r → Fin R) (x : Fin r → ℚ) : ℝ :=
  (∏ w : InfinitePlace ℚ, ∏ i : Fin r, (w (L (fI w i) ⬝ᵥ x) / (⨆ j, w (x j))) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ x) / (⨆ j, v (x j))

def effectiveRationalSingleBound (r R t : ℕ) : ℕ :=
  2 ^ ((16 * (r + R + 1)) ^ (3 * r + 70) *
    ((1 + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((1 + 1) * (t + 1)) + 1) ^ 7))

noncomputable def effectiveRationalListHeight {r R : ℕ} (L : Fin R → Fin r → ℚ) : ℝ :=
  ⨆ j, Height.logHeight (Fin.cons 1 (L j))

/-- The arithmetic theorem as stated over the actual rational number
field, using its intrinsic finite places and logarithmic height. -/
def EffectiveRationalPrimePlaceTheorem : Prop :=
  ∀ (r R t : ℕ) (L : Fin R → Fin r → ℚ) (T : Finset (FinitePlace ℚ))
    (fI : InfinitePlace ℚ → Fin r → Fin R) (fF : FinitePlace ℚ → Fin r → Fin R),
    2 ≤ r → (∀ w, LinearIndependent ℚ (fun i => L (fI w i))) →
    (∀ v ∈ T, LinearIndependent ℚ (fun i => L (fF v i))) →
    ∀ x : Fin r → ℚ, x ≠ 0 →
    effectiveRationalLeftHandSide L T fI fF x ≤
      Real.exp (-((r : ℝ) + 1 / ((t : ℝ) + 1)) * Height.logHeight x) →
    (effectiveRationalSingleBound r R t : ℝ) * (1 + effectiveRationalListHeight L +
      Real.log |(discr ℚ : ℝ)| + ∑ v ∈ T, Real.log v.maximalIdeal.asIdeal.absNorm) <
        Height.logHeight x →
    ∃ y : Fin r → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
      Height.logHeight y ≤ (4 : ℝ)^r * ((r : ℝ) + 1)^2 * (1 + effectiveRationalListHeight L)

theorem normalizedOfEffectiveRationalPrimePlaces (external : EffectiveRationalPrimePlaceTheorem) :
    NormalizedRationalSubspaceTheorem := by
  intro r hr S hs a b t
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let R := Fintype.card (SelectedPlace S × Fin r)
  obtain ⟨L, g, independent, infinity, finite⟩ := rationalFramesFromList S a b
  let v : S ↪ FinitePlace ℚ :=
    ⟨fun p => rationalPrimePlace p.val (hs p.val p.property), rationalPrimePlace_injective S hs⟩
  let T := (univ : Finset S).map v
  let fI (_ : InfinitePlace ℚ) := g none
  let fF (w : FinitePlace ℚ) : Fin r → Fin R :=
    if h : ∃ p, v p = w then g (some h.choose) else g none
  have fFread (p : S) : fF (v p) = g (some p) := by
    let h : ∃ q, v q = v p := ⟨p, rfl⟩
    change (if h : ∃ q, v q = v p then g (some h.choose) else g none) = g (some p)
    rw [dif_pos h, v.injective h.choose_spec]
  have finiteFrame (w : FinitePlace ℚ) (hw : w ∈ T) :
      LinearIndependent ℚ (fun i => L (fF w i)) := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
    rw [fFread]
    exact independent _
  refine ⟨(effectiveRationalSingleBound r R t : ℝ) *
    (1 + effectiveRationalListHeight L + Real.log |(discr ℚ : ℝ)| +
      ∑ w ∈ T, Real.log w.maximalIdeal.asIdeal.absNorm),
    (4 : ℝ)^r * ((r : ℝ) + 1)^2 * (1 + effectiveRationalListHeight L), ?_⟩
  intro x hx primitive cutoff small
  let z : Fin r → ℚ := fun i => x i
  have hz : z ≠ 0 := by
    intro eq
    apply hx
    funext i
    have e : (x i : ℚ) = 0 := congrFun eq i
    exact_mod_cast e
  have height := rationalProjectiveHeight_log_eq z hz
  have arch (w : InfinitePlace ℚ) :
      (⨆ j, w (z j)) = placeMaximum (none : SelectedPlace S) univ x := by
    have entry (i : Fin r) : w (z i) = placeValue (none : SelectedPlace S) (x i : ℚ) := by
      rw [Rat.infinitePlace_apply]
      exact Rat.cast_abs (x i : ℚ)
    simp_rw [entry]
    apply le_antisymm
    · exact ciSup_le (fun i => placeMaximum_spec none x (mem_univ i))
    · obtain ⟨i, _, hi⟩ := placeMaximum_attained (none : SelectedPlace S) univ_nonempty x
      rw [hi]
      exact Finite.le_ciSup_of_le i (le_refl _)
  have nonarch (w : FinitePlace ℚ) : (⨆ j, w (z j)) = 1 :=
    Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one w (integerGcdOfPrimitive x primitive)
  have lhs : effectiveRationalLeftHandSide L T fI fF z =
      normalizedRationalFormsProduct S a b x := by
    unfold effectiveRationalLeftHandSide normalizedRationalFormsProduct
    rw [Fintype.prod_unique]
    simp_rw [rationalInfinitePlaceMultiplicity, pow_one, arch, Rat.infinitePlace_apply, fI,
      dotProduct, infinity, Rat.cast_abs]
    congr 1
    rw [show T = univ.map v from rfl, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro p _
    change (∏ i : Fin r, v p (∑ j, L (fF (v p) i) j * z j) / (⨆ j, v p (z j))) = _
    simp_rw [fFread, finite, nonarch, primitiveFinitePlaceMaximum hs p x primitive, div_one]
    apply Finset.prod_congr rfl
    intro i _
    exact rationalPrimePlace_apply (hs p.val p.property) _
  obtain ⟨y, yn, zy, bound⟩ := external r R t L T fI fF hr
    (fun _ => independent _) finiteFrame z hz
    (by simpa only [lhs, height] using small) (by simpa only [height] using cutoff)
  refine ⟨y, yn, zy, ?_⟩
  rwa [rationalProjectiveHeight_log_eq y yn] at bound

theorem reciprocalOfEffectiveRationalPrimePlaces
    (external : EffectiveRationalPrimePlaceTheorem)
    (specialize : ConstantRaySpecialization) (purity : ConstantRayPurity) :
    ArticleI.Reciprocal :=
  reciprocalOfNormalizedRationalSubspace
    (normalizedOfEffectiveRationalPrimePlaces external) specialize purity

end ArticleI.Manuscript
