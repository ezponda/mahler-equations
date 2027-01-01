import ArticleOne.I4ContactoA1Pure
import ArticleOne.I4DescensoIndependentRoutes
import ArticleOne.I4BaseNormScaleProduct
import ArticleOne.I4DispersaPrintedRatioBasis
import ArticleOne.I4ExternalInputs

/-! R4. Use the two independent proofs from the proof guide in the same
opening theorem. The sole unprovided external theorem is a parameter of
the polynomial branch. The two supplementary results from §12 are checked
on the same objects as that branch. -/

namespace I4R4Final
open ArticleI I4Base I4ExternalInputs I4Dispersa

theorem first : A1 := I4Contacto.PureA1.first

theorem second : A2 := I4Descenso.IndependentRoutes.second

theorem third (mat : MatveevRealQ) : A3 :=
  thirdOfLogs (fun _ hs => logInput_fromMatveevQ (matveevQ_of_realQ mat) hs)

theorem commonAlphabetCases (mat : MatveevRealQ) : I4Base.TheoremA :=
  ⟨first, second, third mat⟩

/-- This includes the reciprocal and polynomial cases with possibly
different alphabets for the individual equations. -/
theorem opening (mat : MatveevRealQ) : OpeningTheorem := by
  intro I inst f α hα sol casesA
  rcases casesA with ⟨S,hs,sz,h⟩ | ⟨b,hb,rfl⟩ | polynomial
  · exact first S hs sz α hα I f h
  · exact I4Descenso.IndependentRoutes.varyingReciprocal hb f sol
  · exact varyingPolynomial (third mat) hα f polynomial

theorem functional : FunctionalPart := I4Base.functionalPart

theorem article (mat : MatveevRealQ) : OpeningTheorem ∧ FunctionalPart :=
  ⟨opening mat, functional⟩

/-- Uniform ratio and contact on the same reduction, with the separation
hypothesis supplied by the rational version of Matveev. -/
theorem contactAndRatio (mat : MatveevRealQ)
    {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    {S : Alphabet} {B : ι → MvPowerSeries S F} {p₀ : ℕ}
    (w : I4Base.Reduction.Model B) (hs : PrimeSet S) (hp : p₀.Prime)
    (out : p₀ ∉ S) (ind : IndependentClasses B) :
    ∃ δ > 0, ∃ s : Scheme S p₀, w.ContactAndPrintedRatio s δ :=
  w.contactAndPrintedRatio hs hp out
    (logInput_fromMatveevQ (matveevQ_of_realQ mat) hs) ind

end I4R4Final
