import ArticleOne.I4DispersaLogInput
import ArticleOne.I4DispersaHouseMeasure
import ArticleOne.I4BaseMeasure

noncomputable section
namespace I4Dispersa
open ArticleI I4Base.Reduction NumberField

variable {K J : Type} [Field K] [NumberField K] [Fintype J] [Nonempty J]
    {S : Alphabet} {B : J → MvPowerSeries S K} {τ : K →+* ℂ} {α : K}

/-- The printed measure and nonvanishing hold at the same arithmetic evaluation. -/
theorem measure_at_house (w : Model B) (hs : PrimeSet S) (logs : LogInput S)
    (ind : IndependentClasses B) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → K) :
    Printed.MeasureConclusion τ (xi B τ α β) := by
  obtain ⟨C,δ,cp,dp,bound⟩ := I4Base.First.measure w hs logs ind nz disc β
  exact Printed.measureForHouse τ (xi B τ α β) cp dp
    (I4Base.First.noRelation w hs logs ind nz disc β) bound

theorem measure_at_house_small (w : Model B) (hs : PrimeSet S) (card : S.card ≤ 1)
    (ind : IndependentClasses B) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → K) :
    Printed.MeasureConclusion τ (xi B τ α β) :=
  measure_at_house w hs (logInput_small hs card) ind nz disc β

theorem measure_at_house_fromMatveevQ (w : Model B) (hs : PrimeSet S) (mat : External.MatveevQ)
    (ind : IndependentClasses B) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → K) :
    Printed.MeasureConclusion τ (xi B τ α β) :=
  measure_at_house w hs (logInput_fromMatveevQ mat hs) ind nz disc β

end I4Dispersa
