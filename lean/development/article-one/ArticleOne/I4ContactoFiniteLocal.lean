import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoFaceDependent
import ArticleOne.I4ContactoStrictDependent
import ArticleOne.I4ContactoFiniteTransport
open ArticleI ArticleI.Manuscript Real Finset NumberField MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section

variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]

theorem finiteStrictLocalBound (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v))
    {f : I → Series} {α : K} (h : Effective.StrictLocalBound (finitePowerEmbedding v φ) f α) :
    Effective.StrictLocalBound φ f α := by
  refine ⟨finitePowerRankAndIdeal v φ α f h.1,fun u => ?_⟩
  obtain ⟨C,h₀,pC,bound⟩ := h.2 u
  let N : ℝ := Module.finrank ℚ E
  have pN : 0 < N := finitePowerPos
  refine ⟨N*C,h₀,mul_pos pN pC,fun P hp deg above => ?_⟩
  have hx := bound P hp deg above
  have hh := finitePowerExpBound v _ _ hx
  rw [finitePowerEval v φ α f P] at hh
  change exp (-((N*C)*height51 P)) ≤ _
  rw [show -((N*C)*height51 P) = -N*(C*height51 P) by ring]
  exact hh

namespace Effective

theorem strictLocalFinite [ExternalInput.Evertse] {ι : Type} [Fintype ι] {S : Alphabet} {α : K} {b : ι → S → ℝ}
    (a : Family S I) (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, mass (b i) ≤ 1)
    (strict : ∑ i, (1-mass (b i)) < 1) (cov : LimitCover (operatorSupport a) b)
    (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v))
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) : StrictLocalBound φ a.series α := by
  obtain ⟨s,h⟩ := strictLocalDependent a pb le strict cov (finitePowerEmbedding v φ) nz
    (finitePowerContracting v φ lt)
  obtain ⟨L,field,contains⟩ := commonField s
  exact finiteStrictLocalBound v φ (h L contains 0 (Or.inl rfl) (finitePowerExtension v φ L))

theorem strictLocalEmptyFinite [IsEmpty I] {f : I → Series} {α : K}
    (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    StrictLocalBound φ f α := by
  obtain ⟨s,h⟩ := strictLocalEmpty (f:=f) (finitePowerEmbedding v φ) nz (finitePowerContracting v φ lt)
  obtain ⟨L,field,contains⟩ := commonField s
  exact finiteStrictLocalBound v φ (h L contains 0 (Or.inl rfl) (finitePowerExtension v φ L))

end Effective

namespace Angles

def FaceLocalBound {F : Type} [NormedField F] (φ : K →+* F) (f : I → Series) (α : K) : Prop :=
    I4Descenso.Specialization.RankAndIdeal φ f α (values51 φ α f) ∧ ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ P : MvPolynomial I ℤ,
      MvPolynomial.map (Int.castRingHom K) P ∉ Ideal.span (generators f α) →
      P.totalDegree ≤ u → h₀ ≤ height51 P →
      exp (-(C₁*height51 P*exp (C₂*(log (log (height51 P)))^exponent))) ≤
        ‖eval₂Hom (Int.castRingHom F) (values51 φ α f) P‖

theorem faceLocalFinite {ι : Type} [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) :
    FaceLocalBound φ f α := by
  obtain ⟨s,h⟩ := faceLocalDependent hs sol (finitePowerEmbedding v φ) nz
    (finitePowerContracting v φ lt) base pos hp hq ne pc a cover
  obtain ⟨L,field,contains⟩ := commonField s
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

end Angles
