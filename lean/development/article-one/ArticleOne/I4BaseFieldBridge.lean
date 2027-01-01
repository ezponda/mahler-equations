import Mathlib.RingTheory.AlgebraicIndependent.Defs
import ArticleOne.I4BaseFieldData
noncomputable section
namespace I4Base.Descent
open MvPolynomial
open scoped Classical NumberField
variable {J σ : Type} [Fintype J] [DecidableEq σ]

theorem overPresentations (D : MvPolynomial σ Alg) (N : J → MvPolynomial σ Alg)
    (α : Alg) (β : J → Alg) (hd : D.coeff 0 = 1) (nz : α ≠ 0)
    (disc : ‖emb α‖ < 1) (y : J → ℂ)
    (h : ∀ L : IntermediateField ℚ Alg, ∀ [NumberField L],
      ∀ (A : MvPolynomial σ L) (M : J → MvPolynomial σ L) (a : L) (b : J → L),
      A.coeff 0 = 1 → MvPolynomial.map (inc L) A = D →
      (∀ i, MvPolynomial.map (inc L) (M i) = N i) → inc L a = α →
      (∀ i, inc L (b i) = β i) → a ≠ 0 → ‖place L a‖ < 1 →
      ∀ Q : MvPolynomial J L, Q ≠ 0 → eval₂Hom (place L) y Q ≠ 0)
    (P : MvPolynomial J Alg) (ne : P ≠ 0) : eval₂Hom emb y P ≠ 0 := by
  apply overAlg (data D N α β) y _ P ne
  intro L inst t
  obtain ⟨A,M,a,b,one,da,mp,aa,bb⟩ := liftData D N α β hd L t
  have an : a ≠ 0 := by intro e; exact nz (by rw [← aa,e,map_zero])
  have ad : ‖place L a‖ < 1 := by simpa only [place,RingHom.comp_apply,aa]
  intro Q q
  let f := algebraMap (𝓞 L) L
  have fi : Function.Injective f := fun _ _ e => Subtype.ext e
  have eq := h L A M a b one da mp aa bb an ad (MvPolynomial.map f Q)
    ((map_ne_zero_iff _ (MvPolynomial.map_injective f fi)).mpr q)
  change eval₂ ((place L).comp f) y Q ≠ 0
  rw [← eval₂_map]
  exact eq
end I4Base.Descent

namespace I4Base.Descent
theorem independent {J : Type} (y : J → ℂ)
    (h : ∀ P : MvPolynomial J Alg, P ≠ 0 → MvPolynomial.eval₂Hom emb y P ≠ 0) :
    AlgebraicIndependent Alg y := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  intro P Q e
  by_contra n
  apply h (P-Q) (sub_ne_zero.mpr n)
  rw [map_sub,sub_eq_zero]
  exact e
end I4Base.Descent
