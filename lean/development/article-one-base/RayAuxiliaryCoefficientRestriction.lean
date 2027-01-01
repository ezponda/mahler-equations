import RayAuxiliaryGaugeQuotient

/-! The auxiliary degree parameters can be chosen after fixing the
coefficient field. The smaller relation ideal is a pullback, so no
descent of a chosen auxiliary tuple is necessary. -/

namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false

noncomputable def rayAuxiliaryFractionExtend {K K' Z : Type} [Field K] [Field K']
    (ι : K →+* K') : RayAuxiliaryField K Z →+* RayAuxiliaryField K' Z :=
  IsLocalization.map (M := nonZeroDivisors (MvPolynomial Z K))
    (T := nonZeroDivisors (MvPolynomial Z K')) (RayAuxiliaryField K' Z) (MvPolynomial.map ι)
      (fun _p hp => mem_nonZeroDivisors_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).2
          (mem_nonZeroDivisors_iff_ne_zero.mp hp)))

theorem rayAuxiliaryFractionExtend_polynomial {K K' Z : Type} [Field K] [Field K']
    (ι : K →+* K') (p : MvPolynomial Z K) :
    rayAuxiliaryFractionExtend ι (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z) p) =
      algebraMap (MvPolynomial Z K') (RayAuxiliaryField K' Z) (MvPolynomial.map ι p) := by
  unfold rayAuxiliaryFractionExtend
  exact IsLocalization.map_eq _ p

noncomputable def rayAuxiliaryRestrictIdeal {K K' Y Z : Type} [Field K] [Field K']
    (ι : K →+* K') (I : RayAuxiliaryIdeal K' Y Z) : RayAuxiliaryIdeal K Y Z :=
  I.comap (MvPolynomial.map (rayAuxiliaryFractionExtend ι))

theorem rayAuxiliaryRestrictIdeal_proper {K K' Y Z : Type} [Field K] [Field K']
    (ι : K →+* K') (I : RayAuxiliaryIdeal K' Y Z)
    (proper : (1 : MvPolynomial Y (RayAuxiliaryField K' Z)) ∉ I) :
    (1 : MvPolynomial Y (RayAuxiliaryField K Z)) ∉ rayAuxiliaryRestrictIdeal ι I := by
  unfold rayAuxiliaryRestrictIdeal
  rwa [Ideal.mem_comap, map_one]

theorem rayAuxiliaryRestrictIdeal_normalize {K K' Y Z : Type} [Field K] [Field K'] [Fintype Y]
    (ι : K →+* K') (I : RayAuxiliaryIdeal K' (Y × Y) Z) (B : Matrix Y Y K) :
    rayAuxiliaryGaugeIdeal B (rayAuxiliaryRestrictIdeal ι I) =
      rayAuxiliaryRestrictIdeal ι (rayAuxiliaryGaugeIdeal (B.map ι) I) := by
  let f := rayAuxiliaryFractionExtend (Z := Z) ι
  have tower : f.comp (algebraMap K (RayAuxiliaryField K Z)) =
      (algebraMap K' (RayAuxiliaryField K' Z)).comp ι := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply K (MvPolynomial Z K),
      IsScalarTower.algebraMap_apply K' (MvPolynomial Z K'), rayAuxiliaryFractionExtend_polynomial,
      algebraMap_eq, algebraMap_eq, MvPolynomial.map_C]
  ext Q
  change MvPolynomial.map f (rayLeftGaugeSubstitution
      (B.map (algebraMap K (RayAuxiliaryField K Z))) Q) ∈ I ↔
    rayLeftGaugeSubstitution ((B.map ι).map (algebraMap K' (RayAuxiliaryField K' Z)))
      (MvPolynomial.map f Q) ∈ I
  rw [rayLeftGaugeSubstitution_map, Matrix.map_map, Matrix.map_map]
  have eq :
      (⇑f ∘ ⇑(algebraMap K (RayAuxiliaryField K Z))) =
        (⇑(algebraMap K' (RayAuxiliaryField K' Z)) ∘ ⇑ι) :=
    congrArg (fun h : K →+* RayAuxiliaryField K' Z => (h : K → RayAuxiliaryField K' Z)) tower
  rw [eq]

/-- Every evaluated auxiliary coefficient can be taken from the
chosen smaller field. In the larger quotient its nonzero image is
preserved, and the same truncation still annihilates the normalized
gauge. -/
theorem rayAuxiliaryRestrictIdeal_evaluation {K K' Y Z : Type} [Field K] [Field K']
    (ι : K →+* K') (I : RayAuxiliaryIdeal K' Y Z)
    (P : MvPolynomial Y (MvPolynomial Z K)) :
    rayAuxiliaryQuotientMap (rayAuxiliaryRestrictIdeal ι I) P = 0 ↔
      rayAuxiliaryQuotientMap I (MvPolynomial.map (MvPolynomial.map ι) P) = 0 := by
  change (Ideal.Quotient.mk (rayAuxiliaryRestrictIdeal ι I))
      (MvPolynomial.map (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)) P) = 0 ↔
    (Ideal.Quotient.mk I) (MvPolynomial.map (algebraMap (MvPolynomial Z K') (RayAuxiliaryField K' Z))
      (MvPolynomial.map (MvPolynomial.map ι) P)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  change MvPolynomial.map (rayAuxiliaryFractionExtend ι)
      (MvPolynomial.map (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)) P) ∈ I ↔
    MvPolynomial.map (algebraMap (MvPolynomial Z K') (RayAuxiliaryField K' Z))
      (MvPolynomial.map (MvPolynomial.map ι) P) ∈ I
  have comp : (rayAuxiliaryFractionExtend ι).comp
      (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)) =
    (algebraMap (MvPolynomial Z K') (RayAuxiliaryField K' Z)).comp (MvPolynomial.map ι) :=
      RingHom.ext (rayAuxiliaryFractionExtend_polynomial ι)
  simp only [MvPolynomial.map_map, comp]

/-- Scalar extension commutes with the finite Taylor operation.
Thus constructing the tuple over the smaller field gives the same
Taylor equations upon returning to the ambient field. -/
theorem rayAuxiliaryTruncate_map {K K' Y Z : Type} [Field K] [Field K'] [Fintype Z] [DecidableEq Z]
    (ι : K →+* K') {d : ℕ} (p : ℕ) (F : MvPowerSeries Z (MvPolynomial Y K))
    (P : Fin (d+1) → MvPowerSeries Z (MvPolynomial Y K)) :
    MvPolynomial.map (MvPolynomial.map ι) (rayAuxiliaryTruncate p F P) =
      rayAuxiliaryTruncate p (MvPowerSeries.map (MvPolynomial.map ι) F)
        (fun j => MvPowerSeries.map (MvPolynomial.map ι) (P j)) := by
  let f := MvPolynomial.map ι (σ := Y)
  let G := ∑ j, P j * F ^ (j : ℕ)
  have opts : MvPowerSeries.map f G = ∑ j, MvPowerSeries.map f (P j) *
      (MvPowerSeries.map f F) ^ (j : ℕ) := by
    simp [G]
  change MvPolynomial.map f (MvPowerSeries.truncTotal p G) =
    MvPowerSeries.truncTotal p (∑ j, MvPowerSeries.map f (P j) * (MvPowerSeries.map f F) ^ (j : ℕ))
  rw [← opts]
  apply MvPolynomial.ext
  intro u
  rw [coeff_map]
  by_cases hu : u.degree < p <;>
    simp [MvPowerSeries.coeff_truncTotal_eq_ite, hu]

end ArticleI.Manuscript
