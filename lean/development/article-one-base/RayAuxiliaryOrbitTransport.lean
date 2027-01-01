import RayAuxiliaryGaugeQuotient
import RayAuxiliaryOrbitValues

/-! The selected polynomial Taylor section passes from the rational
ideal quotient to the regular orbit transport, with its normalizing
constant gauge. -/

namespace ArticleI.Manuscript

open MvPolynomial Filter
open scoped Topology

set_option autoImplicit false

theorem rayOrbitToFraction_injective {Z : Type} (q : Z → ℕ) (α : K) :
    Function.Injective (rayOrbitToFraction q α) := by
  unfold rayOrbitToFraction
  apply IsLocalization.map_injective_of_injective'
  · intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp h) rfl
  · exact Function.injective_id

theorem rayAuxiliary_saturatedPolynomial_regular {Z Y : Type}
    (q : Z → ℕ) (α : K) (k : ℕ → Z → ℕ) (rows : ℕ → Y → ℂ)
    {U : Set ℕ} (hU : RayPiecewiseSyndetic U)
    (P : MvPolynomial Y (MvPolynomial Z K)) :
    let point (t : ℕ) := rayBlockOrbitPoint q α (k t)
    let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let L := orbitRelationIdeal coeff rows U
    (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal coeff rows T = L) →
    (∀ D : MvPolynomial Z K, D ≠ 0 → ∀ᶠ t : ℕ in atTop, eval₂ embed (point t) D ≠ 0) →
    RaySaturatedRelation q α L (MvPolynomial.map (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)) P) →
    MvPolynomial.map (algebraMap (MvPolynomial Z K) (RayOrbitRing q α)) P ∈ L := by
  dsimp only
  intro stable nonzero sat
  obtain ⟨D, Q, hQ, hn, clear⟩ := sat
  let f := algebraMap (MvPolynomial Z K) (RayOrbitRing q α)
  let g := rayOrbitToFraction q α
  let R := MvPolynomial.map f P
  have tower : g.comp f = algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z) := by
    apply RingHom.ext
    intro V
    change rayOrbitToFraction q α (algebraMap (MvPolynomial Z K) (RayOrbitRing q α) V) = _
    unfold rayOrbitToFraction
    exact IsLocalization.map_eq (M := orbitDenominators embed (rayBlockOrbitPoint q α))
      (T := nonZeroDivisors (MvPolynomial Z K)) (g := RingHom.id _) _ V
  have equal : Q = C (f D) * R := by
    apply MvPolynomial.map_injective g (rayOrbitToFraction_injective q α)
    change MvPolynomial.map g Q = MvPolynomial.map g (C (f D) * MvPolynomial.map f P)
    rw [clear, map_mul, MvPolynomial.map_C, MvPolynomial.map_map, tower]
    rw [show g (f D) = (g.comp f) D from rfl, tower]
  rw [equal] at hQ
  apply orbitRelationIdeal_cancelEventually _ _ hU stable (C (f D)) R ?_ hQ
  filter_upwards [nonzero D hn] with t ht
  rw [eval₂Hom_C]
  simpa only [f, orbitRegularValue_polynomial] using ht

theorem rayAuxiliaryNormalize_transport {Z Y R : Type} [Fintype Y] [CommRing R]
    (q : Z → ℕ) (α : K) (k : ℕ → Z → ℕ) (rows : ℕ → Y × Y → ℂ)
    {U : Set ℕ} (hU : RayPiecewiseSyndetic U) (I : RayAuxiliaryIdeal K (Y × Y) Z)
    (B : Matrix Y Y K) (P : MvPolynomial (Y × Y) (MvPolynomial Z K))
    (φ : RayOrbitRing q α →+* R) (G : Matrix Y Y R) :
    let point (t : ℕ) := rayBlockOrbitPoint q α (k t)
    let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let L := orbitRelationIdeal coeff rows U
    (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal coeff rows T = L) →
    (∀ D : MvPolynomial Z K, D ≠ 0 → ∀ᶠ t : ℕ in atTop, eval₂ embed (point t) D ≠ 0) →
    (∀ Q ∈ I, RaySaturatedRelation q α L Q) →
    (∀ Q ∈ L, eval₂Hom φ (fun ij => G ij.1 ij.2) Q = 0) →
    rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal B I) P = 0 →
    eval₂Hom (φ.comp (algebraMap (MvPolynomial Z K) (RayOrbitRing q α)))
      (fun ij => (B.map (φ.comp (rayOrbitConstant q α)) * G) ij.1 ij.2) P = 0 := by
  dsimp only
  intro stable nonzero sat transport zero
  let f := algebraMap (MvPolynomial Z K) (RayOrbitRing q α)
  let j := algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)
  let g := (MvPolynomial.C : K →+* MvPolynomial Z K)
  let Q := rayLeftGaugeSubstitution (B.map g) P
  have hP : MvPolynomial.map j P ∈ rayAuxiliaryGaugeIdeal B I :=
    Ideal.Quotient.eq_zero_iff_mem.1 zero
  have eq : eval₂Hom (φ.comp f) (fun ij : Y × Y => G ij.1 ij.2) Q = 0 := by
    have inI : MvPolynomial.map j Q ∈ I := by
      change rayLeftGaugeSubstitution (B.map (algebraMap K (RayAuxiliaryField K Z)))
        (MvPolynomial.map j P) ∈ I at hP
      change MvPolynomial.map j (rayLeftGaugeSubstitution (B.map g) P) ∈ I
      rw [rayLeftGaugeSubstitution_map, Matrix.map_map]
      have cast : (⇑j ∘ ⇑g) = (algebraMap K (RayAuxiliaryField K Z) : K → _) := by
        funext x
        exact (IsScalarTower.algebraMap_apply K (MvPolynomial Z K) (RayAuxiliaryField K Z) x).symm
      simpa only [cast] using hP
    have reg := rayAuxiliary_saturatedPolynomial_regular q α k rows hU Q stable nonzero (sat _ inI)
    rw [← eval₂Hom_map_hom]
    exact transport _ reg
  have normalized := rayLeftGaugeSubstitution_eval (B.map g) (φ.comp f) G P
  have mat : (B.map g).map (φ.comp f) = B.map (φ.comp (rayOrbitConstant q α)) := rfl
  rw [mat] at normalized
  exact normalized.symm.trans eq

end ArticleI.Manuscript
