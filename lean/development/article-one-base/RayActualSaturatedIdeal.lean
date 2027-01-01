import RayAuxiliaryOrbitTransport

/-! The auxiliary quotient is the saturation of the actual orbit
relations. The ideal contains exactly the displayed rational
relations with a single common nonzero polynomial denominator. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayOrbitToFraction_polynomial {Z : Type} (q : Z → ℕ) (α : K) (P : MvPolynomial Z K) :
    rayOrbitToFraction q α (algebraMap (MvPolynomial Z K) (RayOrbitRing q α) P) =
      algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z) P := by
  unfold rayOrbitToFraction
  exact IsLocalization.map_eq (M := orbitDenominators embed (rayBlockOrbitPoint q α))
    (T := nonZeroDivisors (MvPolynomial Z K)) (g := RingHom.id _) _ P

noncomputable def rayAuxiliarySaturatedIdeal {Z Y : Type} (q : Z → ℕ) (α : K)
    (J : Ideal (MvPolynomial Y (RayOrbitRing q α))) : RayAuxiliaryIdeal K Y Z where
  carrier := RaySaturatedRelation q α J
  zero_mem' := ⟨1, 0, J.zero_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro P Q ⟨D, P', p, dn, relP⟩ ⟨E, Q', hq, en, relQ⟩
    let j := algebraMap (MvPolynomial Z K) (RayOrbitRing q α)
    let k := algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)
    refine ⟨D*E, C (j E) * P' + C (j D) * Q',
      J.add_mem (J.mul_mem_left _ p) (J.mul_mem_left _ hq), mul_ne_zero dn en, ?_⟩
    rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, relP, relQ, map_mul]
    change C (rayOrbitToFraction q α (j E)) * (C (k D) * P) +
      C (rayOrbitToFraction q α (j D)) * (C (k E) * Q) = C (k D * k E) * _
    rw [rayOrbitToFraction_polynomial, rayOrbitToFraction_polynomial, map_mul]
    ring
  smul_mem' := by
    rintro R P ⟨D, P', p, dn, relP⟩
    obtain ⟨E, R', en, relR⟩ := rayOrbit_clearFractionCoefficients q α R
    let k := algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)
    refine ⟨E*D, R' * P', J.mul_mem_left _ p, mul_ne_zero en dn, ?_⟩
    rw [map_mul, relR, relP]
    change (C (k E) * R) * (C (k D) * P) = C (k (E*D)) * (R*P)
    rw [map_mul, map_mul]
    ring

@[simp] theorem rayAuxiliarySaturatedIdeal_mem {Z Y : Type} (q : Z → ℕ) (α : K)
    (J : Ideal (MvPolynomial Y (RayOrbitRing q α)))
    (P : MvPolynomial Y (RayAuxiliaryField K Z)) :
    P ∈ rayAuxiliarySaturatedIdeal q α J ↔ RaySaturatedRelation q α J P := Iff.rfl

theorem rayAuxiliarySaturatedOrbit_proper {Z Y : Type} (q : Z → ℕ) (α : K)
    (k : ℕ → Z → ℕ) (rows : ℕ → Y → ℂ) {U : Set ℕ} (hU : RayPiecewiseSyndetic U)
    (nonzero : ∀ D : MvPolynomial Z K, D ≠ 0 → ∀ᶠ t : ℕ in atTop,
      eval₂ embed (rayBlockOrbitPoint q α (k t)) D ≠ 0) :
    let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    (1 : MvPolynomial Y (RayAuxiliaryField K Z)) ∉
      rayAuxiliarySaturatedIdeal q α (orbitRelationIdeal ev rows U) := by
  dsimp only
  intro member
  obtain ⟨D, Q, hQ, dn, eq⟩ := (rayAuxiliarySaturatedIdeal_mem _ _ _ _).1 member
  let j := algebraMap (MvPolynomial Z K) (RayOrbitRing q α)
  have scalar : Q = C (j D) := by
    apply MvPolynomial.map_injective _ (rayOrbitToFraction_injective q α)
    rw [eq, MvPolynomial.map_C, rayOrbitToFraction_polynomial, mul_one]
  rw [scalar, mem_orbitRelationIdeal] at hQ
  obtain ⟨N, later⟩ := eventually_atTop.1 (nonzero D dn)
  obtain ⟨_, levels⟩ := hU.tail N
  obtain ⟨a, span⟩ := levels 0
  obtain ⟨t, ⟨ht, htN⟩, _, _⟩ := span a le_rfl (by simp)
  have zero := hQ t ht
  change eval₂Hom (orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)) (rows t) (C (j D)) = 0 at zero
  rw [eval₂Hom_C, orbitRegularValue_polynomial] at zero
  exact later t htN zero

end ArticleI.Manuscript
