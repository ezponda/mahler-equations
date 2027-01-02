import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoFiniteLocal
open ArticleI ArticleI.Manuscript Real Finset NumberField
open scoped Classical
namespace I4Contacto
noncomputable section

variable {E I : Type} [Field E] [NumberField E] [Fintype I]

namespace Effective

theorem strictLocalAtPlace [ExternalInput.Evertse] {ι : Type} [Fintype ι] {S : Alphabet} {α : K} {b : ι → S → ℝ}
    (a : Family S I) (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, mass (b i) ≤ 1)
    (strict : ∑ i, (1-mass (b i)) < 1) (cov : LimitCover (operatorSupport a) b)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) : StrictLocalBound φ a.series α := by
  cases v with
  | inr w => exact strictLocalFinite a pb le strict cov w φ nz lt
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s,h⟩ := strictLocalDependent a pb le strict cov φ nz lt
    obtain ⟨L,field,contains⟩ := commonField s
    exact h L contains 1 (Or.inr rfl) (Extension.complex φ L)

theorem strictLocalEmptyAtPlace [IsEmpty I] {f : I → Series} {α : K}
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    StrictLocalBound φ f α := by
  cases v with
  | inr w => exact strictLocalEmptyFinite w φ nz lt
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s,h⟩ := strictLocalEmpty (f:=f) φ nz lt
    obtain ⟨L,field,contains⟩ := commonField s
    exact h L contains 1 (Or.inr rfl) (Extension.complex φ L)

end Effective

namespace Angles

theorem faceLocalAtPlace {ι : Type} [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) : FaceLocalBound φ f α := by
  cases v with
  | inr w => exact faceLocalFinite hs sol w φ nz lt base pos hp hq ne pc a cover
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s,h⟩ := faceLocalDependent hs sol φ nz lt base pos hp hq ne pc a cover
    obtain ⟨L,field,contains⟩ := commonField s
    exact h L contains 1 (Or.inr rfl) (Extension.complex φ L)

end Angles
