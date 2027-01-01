import RayAuxiliaryDimensionBound
import RayAuxiliaryGauge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A constant change of matrix variables preserves the two degree
cutoffs and identifies the bounded parts of the two ideal quotients. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayLeftGaugeSubstitution_map {A R L : Type} [CommRing A] [CommRing R] [Fintype L]
    (B : Matrix L L A) (f : A →+* R) (P : MvPolynomial (L × L) A) :
    MvPolynomial.map f (rayLeftGaugeSubstitution B P) =
      rayLeftGaugeSubstitution (B.map f) (MvPolynomial.map f P) := by
  let g := MvPolynomial.map f (σ := L × L)
  have he : g.comp (rayLeftGaugeSubstitution B).toRingHom =
      (rayLeftGaugeSubstitution (B.map f)).toRingHom.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g, rayLeftGaugeSubstitution]
    · intro ij
      simp [g, rayLeftGaugeSubstitution, Matrix.map_apply]
  exact DFunLike.congr_fun he P

private theorem rayLeftGaugeSubstitution_as_eval {A L : Type} [CommRing A] [Fintype L]
    (B : Matrix L L A) (P : MvPolynomial (L × L) A) :
    rayLeftGaugeSubstitution B P =
      eval₂Hom MvPolynomial.C
        (fun ij : L × L => (B.map (MvPolynomial.C : A →+* MvPolynomial (L × L) A) *
          (show Matrix L L (MvPolynomial (L × L) A) from fun i j => X (i,j))) ij.1 ij.2) P := by
  change aeval _ P = _
  rw [aeval_def]
  rfl

theorem rayLeftGaugeSubstitution_comp {A L : Type} [CommRing A] [Fintype L]
    (B C : Matrix L L A) (P : MvPolynomial (L × L) A) :
    rayLeftGaugeSubstitution C (rayLeftGaugeSubstitution B P) = rayLeftGaugeSubstitution (B * C) P := by
  rw [rayLeftGaugeSubstitution_as_eval C, rayLeftGaugeSubstitution_eval]
  rw [rayLeftGaugeSubstitution_as_eval (B * C), Matrix.map_mul, Matrix.mul_assoc]

theorem rayLeftGaugeSubstitution_one {A L : Type} [CommRing A] [Fintype L] [DecidableEq L]
    (P : MvPolynomial (L × L) A) : rayLeftGaugeSubstitution (1 : Matrix L L A) P = P := by
  rw [rayLeftGaugeSubstitution_as_eval, Matrix.map_one, one_mul] <;> try simp

noncomputable def rayLeftGaugeEquiv {A L : Type} [CommRing A] [Fintype L] [DecidableEq L]
    (B D : Matrix L L A) (hBD : B * D = 1) (hDB : D * B = 1) :
    MvPolynomial (L × L) A ≃ₐ[A] MvPolynomial (L × L) A :=
  AlgEquiv.ofAlgHom (rayLeftGaugeSubstitution B) (rayLeftGaugeSubstitution D)
    (by ext ij; simp [rayLeftGaugeSubstitution_comp, hDB, rayLeftGaugeSubstitution_one])
    (by ext ij; simp [rayLeftGaugeSubstitution_comp, hBD, rayLeftGaugeSubstitution_one])

theorem rayLeftGaugeSubstitution_bidegree {K L Z : Type} [Field K] [Fintype L] [DecidableEq L]
    (B : Matrix L L K) (D H : ℕ) {P : MvPolynomial (L × L) (MvPolynomial Z K)}
    (hP : P ∈ rayAuxiliaryBidegreeSpace K (L × L) Z D H) :
    rayLeftGaugeSubstitution (B.map (MvPolynomial.C : K →+* MvPolynomial Z K)) P ∈
      rayAuxiliaryBidegreeSpace K (L × L) Z D H := by
  classical
  let f := (MvPolynomial.C : K →+* MvPolynomial Z K)
  let g := rayLeftGaugeSubstitution (B.map f)
  have hp := (mem_rayAuxiliaryBidegreeSpace P).1 hP
  apply (mem_rayAuxiliaryBidegreeSpace _).2
  refine ⟨(rayLeftGaugeSubstitution_totalDegree _ _).trans hp.1, ?_⟩
  have coeff : g P ∈ coeffsIn (L × L) (RayDegreeSpace Z K H) := by
    conv in (g P) => rw [P.as_sum]
    rw [map_sum]
    apply Submodule.sum_mem
    intro b _
    rw [show monomial b (P.coeff b) = C (P.coeff b) * monomial b 1 by
      rw [C_mul_monomial, mul_one]]
    rw [map_mul]
    have constant : g (C (P.coeff b)) = C (P.coeff b) := g.commutes (P.coeff b)
    rw [constant]
    have mapped : g (monomial b 1) =
        MvPolynomial.map f (rayLeftGaugeSubstitution B (monomial b 1)) := by
      rw [rayLeftGaugeSubstitution_map]
      have eq : MvPolynomial.map f (monomial b (1 : K)) = monomial b 1 := by
        simp only [MvPolynomial.map_monomial, map_one]
      rw [eq]
    rw [mapped]
    apply mem_coeffsIn.2
    intro u
    rw [coeff_C_mul, coeff_map]
    have h := (RayDegreeSpace Z K H).smul_mem
      ((rayLeftGaugeSubstitution B (monomial b 1)).coeff u)
      ((mem_restrictTotalDegree _ _ _).2 (hp.2 b))
    simpa [f, MvPolynomial.smul_eq_C_mul, mul_comm] using h
  exact fun u => (mem_restrictTotalDegree _ _ _).1 (mem_coeffsIn.1 coeff u)

noncomputable def rayAuxiliaryGaugeIdeal {K L Z : Type} [Field K] [Fintype L]
    (B : Matrix L L K) (I : RayAuxiliaryIdeal K (L × L) Z) :
    RayAuxiliaryIdeal K (L × L) Z :=
  I.comap (rayLeftGaugeSubstitution (B.map (algebraMap K (RayAuxiliaryField K Z)))).toRingHom

/-- The pullback ideal has exactly the same finite cutoffs after a
constant invertible change in the matrix variables. -/
theorem rayAuxiliaryGaugeQuotientSpace_rank {K L Z : Type} [Field K] [Fintype L] [DecidableEq L]
    (B D : Matrix L L K) (hBD : B*D = 1) (hDB : D*B = 1)
    (I : RayAuxiliaryIdeal K (L × L) Z) (m H : ℕ) :
    Module.finrank K (rayAuxiliaryQuotientSpace (rayAuxiliaryGaugeIdeal B I) m H) =
      Module.finrank K (rayAuxiliaryQuotientSpace I m H) := by
  let R := MvPolynomial Z K
  let F := RayAuxiliaryField K Z
  let j := algebraMap R F
  let f := (MvPolynomial.C : K →+* R)
  let k := algebraMap K F
  have tower : j.comp f = k := IsScalarTower.algebraMap_eq K R F |>.symm
  let e := rayLeftGaugeEquiv (B.map k) (D.map k)
    (by rw [← Matrix.map_mul, hBD, Matrix.map_one] <;> simp)
    (by rw [← Matrix.map_mul, hDB, Matrix.map_one] <;> simp)
  let J := rayAuxiliaryGaugeIdeal B I
  have idealEq : I = J.map e.toRingHom := by
    exact (Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm
  let E := (Ideal.quotientEquivAlg J I e idealEq).restrictScalars K
  let g := rayLeftGaugeSubstitution (B.map f)
  let ginv := rayLeftGaugeSubstitution (D.map f)
  have commute (P : MvPolynomial (L × L) R) :
      E (rayAuxiliaryQuotientMap J P) = rayAuxiliaryQuotientMap I (g P) := by
    change Ideal.Quotient.mk I (rayLeftGaugeSubstitution (B.map k) (MvPolynomial.map j P)) =
      Ideal.Quotient.mk I (MvPolynomial.map j (rayLeftGaugeSubstitution (B.map f) P))
    rw [rayLeftGaugeSubstitution_map, Matrix.map_map]
    change _ = Ideal.Quotient.mk I (rayLeftGaugeSubstitution (B.map (j.comp f)) (MvPolynomial.map j P))
    rw [tower]
  have inverse (P : MvPolynomial (L × L) R) : g (ginv P) = P := by
    change rayLeftGaugeSubstitution (B.map f) (rayLeftGaugeSubstitution (D.map f) P) = P
    rw [rayLeftGaugeSubstitution_comp, ← Matrix.map_mul, hDB, Matrix.map_one, rayLeftGaugeSubstitution_one] <;> simp
  have spaces : (rayAuxiliaryQuotientSpace J m H).map E.toLinearEquiv.toLinearMap =
      rayAuxiliaryQuotientSpace I m H := by
    ext x
    constructor
    · rintro ⟨y, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨g P, rayLeftGaugeSubstitution_bidegree B m H hP, (commute P).symm⟩
    · rintro ⟨P, hP, rfl⟩
      refine ⟨rayAuxiliaryQuotientMap J (ginv P), ⟨ginv P,
        rayLeftGaugeSubstitution_bidegree D m H hP, rfl⟩, ?_⟩
      change E (rayAuxiliaryQuotientMap J (ginv P)) = rayAuxiliaryQuotientMap I P
      rw [commute, inverse]
  exact (E.toLinearEquiv.ofSubmodules _ _ spaces).finrank_eq

/-- The normalized relation ideal is the target of the Taylor
truncation. Its dimension is strictly below the number of unknowns
computed in the original relation ideal. -/
theorem rayAuxiliaryGaugeQuotientSpace_strict {K L Z : Type} [Field K] [Fintype L] [DecidableEq L]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (B D : Matrix L L K) (hBD : B*D = 1) (hDB : D*B = 1)
    (I : RayAuxiliaryIdeal K (L × L) Z)
    (hI : (1 : MvPolynomial (L × L) (RayAuxiliaryField K Z)) ∉ I)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (budget : (2 * Fintype.card (L × L) + 1) ^ Fintype.card (L × L) *
      (2 * a * Fintype.card Z) ^ Fintype.card Z < d + 1) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      Module.finrank K (rayAuxiliaryQuotientSpace (rayAuxiliaryGaugeIdeal B I)
        (2 * Fintype.card (L × L) * d) (a * H - 1)) <
        (d + 1) * Module.finrank K (rayAuxiliaryQuotientSpace I (Fintype.card (L × L) * d) H) := by
  obtain ⟨H₀, bounds⟩ := rayAuxiliaryQuotientSpace_strict I hI a d ha hd budget
  refine ⟨H₀, fun H hH => ?_⟩
  rw [rayAuxiliaryGaugeQuotientSpace_rank B D hBD hDB I]
  exact bounds H hH

end ArticleI.Manuscript
