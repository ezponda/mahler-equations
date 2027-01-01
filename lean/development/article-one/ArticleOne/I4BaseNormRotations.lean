import ArticleOne.I4BaseNormFourier
import ArticleOne.I4BaseNormRing
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

namespace I4Base.Norm

open AddChar Finset MvPolynomial
open scoped Classical

variable {σ F : Type} [DecidableEq σ] [Fintype σ] [Field F] {b : ℕ}

private def rootValue (ζ : rootsOfUnity b F) : F := ((ζ : Fˣ) : F)

private theorem rootValue_pow (ζ : rootsOfUnity b F) : rootValue ζ ^ b = 1 :=
  (mem_rootsOfUnity' b (ζ : Fˣ)).mp ζ.property

/-- Substitute `ζᵢ Xᵢ` for `Xᵢ`, keeping the coefficient field fixed. -/
def rotation (ζ : σ → rootsOfUnity b F) : MvPolynomial σ F →+* MvPolynomial σ F :=
  eval₂Hom C fun i => C (rootValue (ζ i)) * X i

omit [DecidableEq σ] [Fintype σ] in
theorem rotation_X (ζ : σ → rootsOfUnity b F) (i : σ) :
    rotation ζ (X i) = C ((ζ i : Fˣ) : F) * X i := by
  simp [rotation, rootValue]

omit [DecidableEq σ] in
private theorem rotation_monomial (ζ : σ → rootsOfUnity b F) (a : σ →₀ ℕ) (c : F) :
    rotation ζ (monomial a c) = monomial a ((∏ i, rootValue (ζ i) ^ a i) * c) := by
  classical
  rw [rotation, eval₂Hom_monomial, Finsupp.prod_pow, monomial_eq, Finsupp.prod_pow, map_mul]
  simp_rw [mul_pow, ← map_pow]
  rw [prod_mul_distrib, ← map_prod]
  ac_rfl

theorem rotation_coeff (ζ : σ → rootsOfUnity b F) (D : MvPolynomial σ F) (a : σ →₀ ℕ) :
    (rotation ζ D).coeff a = (∏ i, rootValue (ζ i) ^ a i) * D.coeff a := by
  induction D using MvPolynomial.induction_on' with
  | monomial e c => rw [rotation_monomial]; by_cases h : e = a <;> simp [coeff_monomial, h]
  | add P Q hp hq =>
    change (lcoeff F a) (rotation ζ (P + Q)) = _ * (lcoeff F a) (P + Q)
    rw [map_add, map_add, map_add, mul_add]
    exact congrArg₂ (· + ·) hp hq

variable [NeZero b]

private def tupleChar (ζ : σ → rootsOfUnity b F) : AddChar (σ → ZMod b) F :=
  ∑ i, (zmodChar b (rootValue_pow (ζ i))).compAddMonoidHom (Pi.evalAddMonoidHom _ i)

omit [DecidableEq σ] in
private theorem tupleChar_apply (ζ : σ → rootsOfUnity b F) (v : σ → ZMod b) :
    tupleChar ζ v = ∏ i, zmodChar b (rootValue_pow (ζ i)) (v i) := by
  simp [tupleChar, AddChar.sum_apply]

private theorem tupleChar_single (ζ : σ → rootsOfUnity b F) (j : σ) :
    tupleChar ζ (Pi.single j 1) = rootValue (ζ j) := by
  rw [tupleChar_apply, prod_eq_single j]
  · rw [Pi.single_eq_same, ← Nat.cast_one, zmodChar_apply']
    simp
  · intro i _ ne
    rw [Pi.single_eq_of_ne ne, AddChar.map_zero_eq_one]
  · simp

private theorem tupleChar_injective :
    Function.Injective (tupleChar : (σ → rootsOfUnity b F) → AddChar (σ → ZMod b) F) := by
  intro ζ η eq
  funext j
  apply Subtype.ext
  apply Units.ext
  change rootValue (ζ j) = rootValue (η j)
  rw [← tupleChar_single ζ j, ← tupleChar_single η j, eq]

private theorem weightedSlices_eq_rotation (ζ : σ → rootsOfUnity b F) (D : MvPolynomial σ F) :
    weightedSlices (modExp σ b) (tupleChar ζ) D = rotation ζ D := by
  apply MvPolynomial.ext
  intro a
  rw [weightedSlices_coeff, rotation_coeff, tupleChar_apply]
  congr 1
  apply prod_congr rfl
  intro i _
  exact zmodChar_apply' (rootValue_pow (ζ i)) (a i)

local instance rootsFintype : Fintype (rootsOfUnity b F) := Fintype.ofFinite _

/-- The product indexed by all tuples of `b`-th roots, as in R4 §12.2. -/
def rootProduct (D : MvPolynomial σ F) : MvPolynomial σ F :=
  ∏ ζ : σ → rootsOfUnity b F, rotation ζ D

variable [NeZero (b : F)] [HasEnoughRootsOfUnity F b]

theorem den_eq_rootProduct (D : MvPolynomial σ F) : den b D = rootProduct (b := b) D := by
  classical
  let e : (σ → ZMod b) ≃ (σ → rootsOfUnity b F) := Fintype.equivOfCardEq (by
    have h : Fintype.card (rootsOfUnity b F) = b := by
      rw [← Nat.card_eq_fintype_card, HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, h])
  let ψ : (σ → ZMod b) ↪ AddChar (σ → ZMod b) F :=
    ⟨tupleChar ∘ e, tupleChar_injective.comp e.injective⟩
  have hcard : (Fintype.card (σ → ZMod b) : F) ≠ 0 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    exact pow_ne_zero _ (NeZero.ne _)
  rw [den, det_eq_prod_weightedSlices _ ψ hcard]
  exact Fintype.prod_equiv e _ _ fun i => weightedSlices_eq_rotation (e i) D

theorem mapDen_eq_rootProduct {R : Type} [CommRing R] (f : R →+* F) (D : MvPolynomial σ R) :
    MvPolynomial.map f (den b D) = rootProduct (b := b) (MvPolynomial.map f D) := by
  rw [mapDen, den_eq_rootProduct]

end I4Base.Norm
