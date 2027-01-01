import ArticleOne.I4DescensoRotationClass
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

namespace I4Descenso.Rotation
open Polynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

abbrev AlgebraicComplex := ↥(algebraicClosure ℚ ℂ)

def algebraicEmbedding (φ : F →+* ℂ) : F →+* AlgebraicComplex :=
  φ.codRestrict (algebraicClosure ℚ ℂ).toSubsemiring fun x =>
    (mem_algebraicClosure_iff' (F := ℚ)).mpr
      ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map φ.toRatAlgHom)

theorem algebraicEmbedding_bijective (φ : F →+* ℂ) :
    Function.Bijective (algebraicEmbedding φ) := by
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  have eq : (algebraicEmbedding φ).comp (algebraMap ℚ F) =
      algebraMap ℚ AlgebraicComplex := by
    ext x
    simp
  have integrality : ((algebraicEmbedding φ).comp (algebraMap ℚ F)).IsIntegral := by
    rw [eq]
    exact Algebra.IsIntegral.isIntegral
  exact integrality.tower_top

def relabel (σ φ : F →+* ℂ) : F ≃+* F :=
  (RingEquiv.ofBijective (algebraicEmbedding φ) (algebraicEmbedding_bijective φ)).trans
    (RingEquiv.ofBijective (algebraicEmbedding σ) (algebraicEmbedding_bijective σ)).symm

theorem relabel_comp (σ φ : F →+* ℂ) : σ.comp (relabel σ φ).toRingHom = φ := by
  ext x
  let g := RingEquiv.ofBijective (algebraicEmbedding σ) (algebraicEmbedding_bijective σ)
  exact congrArg Subtype.val (g.apply_symm_apply (algebraicEmbedding φ x))

theorem liftRotation (σ : F →+* ℂ) {e : ℕ} (ep : 0 < e) {ζ : ℂ} (root : ζ^e = 1) :
    ∃ a : F, a^e = 1 ∧ σ a = ζ := by
  have int : IsIntegral ℚ ζ := by
    refine ⟨X^e-1,monic_X_pow_sub ?_,?_⟩
    · simpa using ep
    · simp [root]
  let z : AlgebraicComplex := ⟨ζ,(mem_algebraicClosure_iff' (F := ℚ)).mpr int⟩
  obtain ⟨a,ha⟩ := (algebraicEmbedding_bijective σ).2 z
  have val : σ a = ζ := congrArg Subtype.val ha
  refine ⟨a,σ.injective ?_,val⟩
  rw [map_pow,map_one,val,root]

def CyclotomicAt (φ : F →+* ℂ) (D : Polynomial F) : Prop :=
  ∀ w : ℂ, D.eval₂ φ w = 0 → ∃ n : ℕ, 0 < n ∧ w^n = 1

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem cyclotomicAt_iff (φ : F →+* ℂ) {D : Polynomial F} (nz : D ≠ 0) :
    CyclotomicAt φ D ↔ ∀ x : F, D.eval x = 0 → ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  constructor
  · intro h x hx
    have eq : D.eval₂ φ (φ x) = 0 := by rw [Polynomial.eval₂_at_apply,hx,map_zero]
    obtain ⟨n,np,root⟩ := h (φ x) eq
    exact ⟨n,np,φ.injective (by rw [map_pow,map_one,root])⟩
  · intro h w hw
    have root : (D.map φ).IsRoot w := by rwa [Polynomial.IsRoot,Polynomial.eval_map]
    obtain ⟨x,rfl⟩ := (IsAlgClosed.splits D).mem_range_of_isRoot nz root
    rw [Polynomial.eval₂_at_apply, map_eq_zero_iff φ φ.injective] at hw
    obtain ⟨n,np,root⟩ := h x hw
    exact ⟨n,np,by rw [← map_pow,root,map_one]⟩

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem cyclotomicAt_map (φ : F →+* ℂ) (τ : F ≃+* F) {D : Polynomial F}
    (nz : D ≠ 0) (h : CyclotomicAt φ D) : CyclotomicAt φ (D.map τ.toRingHom) := by
  rw [cyclotomicAt_iff φ (Polynomial.map_ne_zero (f := τ.toRingHom) nz)]
  intro y root
  obtain ⟨x,rfl⟩ := τ.surjective y
  have eq : D.eval x = 0 := by
    change (D.map τ.toRingHom).eval (τ.toRingHom x) = 0 at root
    rwa [Polynomial.eval_map_apply,map_eq_zero_iff τ.toRingHom τ.injective] at root
  obtain ⟨n,np,unit⟩ := (cyclotomicAt_iff φ nz).mp h x eq
  refine ⟨n,np,?_⟩
  change (τ.toRingHom x)^n = 1
  rw [← map_pow,unit,map_one]

end
end I4Descenso.Rotation
