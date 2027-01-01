import ArticleOne.I4ContactoAffineHouse
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
open ArticleI Finset NumberField MvPolynomial Real
open scoped Classical
namespace I4Contacto
noncomputable section

theorem polynomialIntegralHouse {J : Type} (L : IntermediateField ℚ K) [NumberField L]
    (P : MvPolynomial J L) :
    ∃ (D : ℕ) (H : ℝ), 0 < D ∧
      IntegralHouse L (C (D:K)*MvPolynomial.map L.val.toRingHom P) H := by
  obtain ⟨D,pD,integral⟩ := clearIntegralMultiples L (P.support.image P.coeff)
  let H := ∑ d ∈ P.support, ∑ σ : L →ₐ[ℚ] ℂ, ‖σ ((D:L)*P.coeff d)‖
  have pH : 0 ≤ H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨D,H,pD,fun d => ⟨(D:L)*P.coeff d,?_,?_,?_⟩⟩
  · rw [coeff_C_mul,coeff_map]
    change L.val.toRingHom ((D:L)*P.coeff d) = _
    rw [map_mul,map_natCast]
  · by_cases hd : d ∈ P.support
    · exact integral _ (mem_image_of_mem _ hd)
    · rw [notMem_support_iff.mp hd,mul_zero]
      exact isIntegral_zero
  · intro σ
    by_cases hd : d ∈ P.support
    · exact (single_le_sum (f:=fun τ : L →ₐ[ℚ] ℂ => ‖τ ((D:L)*P.coeff d)‖)
        (fun _ _ => norm_nonneg _) (mem_univ σ)).trans
        (single_le_sum (f:=fun i => ∑ τ : L →ₐ[ℚ] ℂ, ‖τ ((D:L)*P.coeff i)‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hd)
    · rwa [notMem_support_iff.mp hd,mul_zero,map_zero,norm_zero]

theorem basisIndependentOfHouse {F J : Type} [NormedField F] (φ : K →+* F) (y : J → F)
    (L : IntermediateField ℚ K) [NumberField L]
    (nonvanish : ∀ u : ℕ, ∃ h₀ : ℝ, ∀ (P : MvPolynomial J K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      eval₂Hom φ y P ≠ 0) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K y := by
  let : Algebra K F := φ.toAlgebra
  let : Algebra ℚ F := ((algebraMap K F).comp (algebraMap ℚ K)).toAlgebra
  let : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' rfl
  apply (Algebra.IsAlgebraic.algebraicIndependent_iff ℚ K).mp
  apply algebraicIndependent_iff.mpr
  intro P vanishes
  by_contra hp
  let PL := MvPolynomial.map (algebraMap ℚ L) P
  let PK := MvPolynomial.map L.val.toRingHom PL
  have nzPK : PK ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective L.val.toRingHom L.val.injective)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.map_injective (algebraMap ℚ L) (algebraMap ℚ L).injective)).mpr hp)
  have ev : eval₂Hom φ y PK = 0 := by
    change eval₂Hom φ y (MvPolynomial.map L.val.toRingHom (MvPolynomial.map (algebraMap ℚ L) P)) = 0
    rw [eval₂Hom_map_hom,eval₂Hom_map_hom]
    have eq : (φ.comp L.val.toRingHom).comp (algebraMap ℚ L) = algebraMap ℚ F := by
      exact Subsingleton.elim _ _
    rw [eq]
    exact vanishes
  obtain ⟨D,H,pD,house⟩ := polynomialIntegralHouse L PL
  let Q := C (D:K)*PK
  obtain ⟨h₀,bound⟩ := nonvanish Q.totalDegree
  let h := max h₀ (log (max 1 H))
  have p : 0 < max 1 H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have large : H ≤ exp h := (le_max_right _ _).trans
    ((exp_log p).ge.trans (exp_le_exp.mpr (le_max_right _ _)))
  have house' : IntegralHouse L Q (exp h) := by
    intro j
    obtain ⟨x,xe,xi,xh⟩ := house j
    exact ⟨x,xe,xi,fun σ => (xh σ).trans large⟩
  have d : (D:K) ≠ 0 := by exact_mod_cast pD.ne'
  apply bound Q h (mul_ne_zero (C_ne_zero.mpr d) nzPK) le_rfl (le_max_left _ _) house'
  change eval₂Hom φ y (C (D:K)*PK) = 0
  rw [map_mul,ev,mul_zero]
