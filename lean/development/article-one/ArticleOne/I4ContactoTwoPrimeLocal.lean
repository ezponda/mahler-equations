import ArticleOne.I4ContactoTwoPrimeDependent
import ArticleOne.I4ContactoFamily51

open ArticleI ArticleI.Manuscript Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

variable {E I : Type} [Field E] [NumberField E] [Fintype I]

/-- §7 at a prescribed contracting place for the support of §6.4. -/
theorem twoPrimeLocalAtPlace {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : TwoPrimeSupport p q c loss (Effective.support a)) : FaceLocalBound φ f α := by
  cases v with
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s,h⟩ := twoPrimeLocalDependent hs sol φ nz lt hp hq ne pc a cover
    obtain ⟨L,field,contains⟩ := commonField s
    exact h L contains 1 (Or.inr rfl) (Extension.complex φ L)
  | inr w =>
    obtain ⟨s,h⟩ := twoPrimeLocalDependent hs sol (finitePowerEmbedding w φ) nz
      (finitePowerContracting w φ lt) hp hq ne pc a cover
    obtain ⟨L,field,contains⟩ := commonField s
    obtain ⟨rank,bounds⟩ := h L contains 0 (Or.inl rfl) (finitePowerExtension w φ L)
    refine ⟨finitePowerRankAndIdeal w φ α f rank,fun u => ?_⟩
    obtain ⟨C₁,C₂,h₀,p₁,p₂,bound⟩ := bounds u
    let N : ℝ := Module.finrank ℚ E
    have pN : 0 < N := finitePowerPos
    refine ⟨N*C₁,C₂,h₀,mul_pos pN p₁,p₂,fun P out deg above => ?_⟩
    have estimate := finitePowerExpBound w _ _ (bound P out deg above)
    rw [finitePowerEval w φ α f P] at estimate
    simpa only [mul_assoc, neg_mul] using estimate

/-- The support in the hypothesis is the family's operator support before expanding seeds. -/
theorem twoPrimeFamilyAtPlace {S : Alphabet} {α : K} (a : Family S I)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (cover : TwoPrimeSupport p q c loss (operatorSupport a)) :
    FaceLocalBound φ a.series α :=
  twoPrimeLocalAtPlace a.primes (Effective.solutions a) v φ nz lt hp hq ne pc (Effective.rows a)
    (fun t ht => cover t ((Effective.exactSupport a t).mp ht))

end
end I4Contacto.Angles
