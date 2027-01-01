import RayAuxiliaryQuotient
import RayFractionTransport
import RayRecurrentIdeal

/-! A bounded polynomial outside the saturated ideal is nonzero
on a piecewise-syndetic set of actual orbit evaluations. -/

namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false

theorem rayAuxiliaryOrbitPolynomial_nonvanishing {Z Y : Type}
    (q : Z → ℕ) (α : K) (k : ℕ → Z → ℕ) (rows : ℕ → Y → ℂ)
    {U W : Set ℕ} (hW : RayPiecewiseSyndetic W) (sub : W ⊆ U)
    (P : MvPolynomial Y (MvPolynomial Z K)) :
    let point (t : ℕ) := rayBlockOrbitPoint q α (k t)
    let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let L := orbitRelationIdeal coeff rows U
    (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal coeff rows T = L) →
    ¬ RaySaturatedRelation q α L (MvPolynomial.map (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)) P) →
    RayPiecewiseSyndetic {t ∈ W | eval₂Hom (eval₂Hom embed (point t)) (rows t) P ≠ 0} := by
  let point (t : ℕ) := rayBlockOrbitPoint q α (k t)
  let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
  let L := orbitRelationIdeal coeff rows U
  let value (t : ℕ) := eval₂Hom (eval₂Hom embed (point t)) (rows t) P
  let T₀ := {t ∈ W | value t = 0}
  let T₁ := {t ∈ W | value t ≠ 0}
  dsimp only
  intro stable outside
  change RayPiecewiseSyndetic T₁
  have partition : T₀ ∪ T₁ = W := by
    ext t
    change (_ ∧ value t = 0) ∨ (_ ∧ value t ≠ 0) ↔ _
    by_cases h : value t = 0 <;> simp [h]
  have many : RayPiecewiseSyndetic (T₀ ∪ T₁) := by
    rw [partition]
    exact hW
  refine (RayPiecewiseSyndetic.union_iff.1 many).resolve_left ?_
  intro large
  let f := algebraMap (MvPolynomial Z K) (RayOrbitRing q α)
  let Q := MvPolynomial.map f P
  have membership : Q ∈ orbitRelationIdeal coeff rows T₀ := by
    apply (mem_orbitRelationIdeal coeff rows T₀ Q).2
    intro t ht
    have comp : (coeff t).comp f = eval₂Hom embed (point t) := by
      apply RingHom.ext
      intro R
      exact orbitRegularValue_polynomial embed (rayBlockOrbitPoint q α) (k t) R
    change eval₂Hom (coeff t) (rows t) (MvPolynomial.map f P) = 0
    rw [eval₂Hom_map_hom, comp]
    exact ht.2
  have inL : Q ∈ L := by
    have eq : orbitRelationIdeal coeff rows T₀ = L := stable T₀ (fun _ ht => sub ht.1) large
    rwa [← eq]
  apply outside
  refine ⟨1, Q, inL, one_ne_zero, ?_⟩
  have cast : (rayOrbitToFraction q α).comp f = algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z) := by
    apply RingHom.ext
    intro R
    change rayOrbitToFraction q α (algebraMap (MvPolynomial Z K) (RayOrbitRing q α) R) = _
    unfold rayOrbitToFraction
    exact IsLocalization.map_eq (M := orbitDenominators embed (rayBlockOrbitPoint q α))
      (T := nonZeroDivisors (MvPolynomial Z K)) (g := RingHom.id _) _ R
  change MvPolynomial.map (rayOrbitToFraction q α) (MvPolynomial.map f P) = _
  rw [MvPolynomial.map_map, cast]
  simp

end ArticleI.Manuscript
