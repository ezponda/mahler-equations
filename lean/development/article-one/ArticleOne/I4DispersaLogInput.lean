import ArticleOne.I4DispersaExternal
import ArticleOne.I4DispersaOrderResult

namespace I4Dispersa
open ArticleI

theorem externalLogs_iff_linearLogs (S : Alphabet) (A X : ℝ) :
    External.Logs S A X ↔ LinearLogs S A X :=
  Iff.rfl

theorem logInput_small {S : Alphabet} (hs : PrimeSet S) (card : S.card ≤ 1) :
    LogInput S := by
  obtain ⟨A, X, nonneg, logs⟩ := External.small (fun p hp => (hs p hp).two_le) card
  exact ⟨A, X, nonneg, (externalLogs_iff_linearLogs S A X).mp logs⟩

theorem logInput_fromMatveevQ {S : Alphabet} (mat : External.MatveevQ) (hs : PrimeSet S) :
    LogInput S := by
  obtain ⟨A, X, nonneg, logs⟩ := External.fromMatveevQ mat (fun p hp => (hs p hp).two_le)
  exact ⟨A, X, nonneg, (externalLogs_iff_linearLogs S A X).mp logs⟩

end I4Dispersa
