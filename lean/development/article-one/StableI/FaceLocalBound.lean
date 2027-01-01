import StableI.Face.ChainFinal
import ArticleOne.I4ContactoLocalAtPlace

/-!
# Theorem 8.1 under the face condition without the subspace theorem

**Generated file. Do not edit.** Produced by `lean/tools/derive_face_chain.py`
from the pinned baseline (commit `f5e36566cd78c1bb2818e6f7aa22e1711920bc04`). Each theorem below is a verbatim
copy of the historical theorem of the same name, with exactly these changes:

* the argument `arith : RationalPadicSubspaceTheorem` is replaced by
  `provider : RayMultiplierSupply`;
* the call of `I4Contacto.Angles.r4RayMultipliers` becomes `provider.apply`;
* `I4Descenso.arithmetic` (the subspace theorem) becomes
  `elementaryRayMultipliers`;
* calls between the copied theorems go to the copies in `StableI.Face`;
* uses of `I4Descenso.Specialization.RankAndIdeal`,
  `I4Contacto.AffineClassBasis.evaluatedRankAndIdeal` and
  `I4Contacto.Extension.complex` go to their verbatim copies in
  `StableI.Face.Evaluation` (see `Evaluation.lean`).
* `commonField s` is written `I4Contacto.commonField s`, the declaration it denotes in the original
  namespace (outside it the short name is ambiguous);

Sources (SHA-256):
* `ArticleOne/I4ContactoFiniteLocal.lean` · `faceLocalFinite` · `3f1b53d2b7c1375d36e9257d0ae5df023a0ff5248b0ed1ff8d541b6aa056ecef`
* `ArticleOne/I4ContactoLocalAtPlace.lean` · `faceLocalAtPlace` · `8de6e4f2c4b89a0905c00f6856b580a2f78a919f3874e6f1489f968c355d7471`
-/

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Real Finset NumberField
  MvPolynomial
open scoped Classical

namespace StableI.Face
noncomputable section

section
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]

/-- Copy of `I4Contacto.Angles.faceLocalFinite` from `ArticleOne/I4ContactoFiniteLocal.lean`. -/
theorem faceLocalFinite {ι : Type} [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) :
    FaceLocalBound φ f α := by
  obtain ⟨s,h⟩ := StableI.Face.faceLocalDependent hs sol (finitePowerEmbedding v φ) nz
    (finitePowerContracting v φ lt) base pos hp hq ne pc a cover
  obtain ⟨L,field,contains⟩ := I4Contacto.commonField s
  obtain ⟨rank,bounds⟩ := h L contains 0 (Or.inl rfl) (finitePowerExtension v φ L)
  refine ⟨finitePowerRankAndIdeal v φ α f rank,fun u => ?_⟩
  obtain ⟨C₁,C₂,h₀,p₁,p₂,bound⟩ := bounds u
  let N : ℝ := Module.finrank ℚ E
  have pN : 0 < N := finitePowerPos
  refine ⟨N*C₁,C₂,h₀,mul_pos pN p₁,p₂,fun P out deg above => ?_⟩
  have hh := finitePowerExpBound v _ _ (bound P out deg above)
  rw [finitePowerEval v φ α f P] at hh
  change exp (-((N*C₁)*height51 P*exp (C₂*(log (log (height51 P)))^exponent))) ≤ _
  rw [show -((N*C₁)*height51 P*exp (C₂*(log (log (height51 P)))^exponent)) =
    -N*(C₁*(height51 P*exp (C₂*(log (log (height51 P)))^exponent))) by ring]
  simpa only [mul_assoc] using hh

end

section
variable {E I : Type} [Field E] [NumberField E] [Fintype I]

/-- Copy of `I4Contacto.Angles.faceLocalAtPlace` from `ArticleOne/I4ContactoLocalAtPlace.lean`. -/
theorem faceLocalAtPlace {ι : Type} [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) : FaceLocalBound φ f α := by
  cases v with
  | inr w => exact StableI.Face.faceLocalFinite hs sol w φ nz lt base pos hp hq ne pc a cover
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s,h⟩ := StableI.Face.faceLocalDependent hs sol φ nz lt base pos hp hq ne pc a cover
    obtain ⟨L,field,contains⟩ := I4Contacto.commonField s
    exact h L contains 1 (Or.inr rfl) (Extension.complex φ L)

end

end
end StableI.Face
