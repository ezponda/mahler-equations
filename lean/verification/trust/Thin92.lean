import trust.EvLink
import CandidateI.Thin.FinalMain

/-!
# Theorem `thin` (b) of Article I from Evertse's corollary

`CandidateI.Thin.Final.thin_of_ev` proves Theorem 9.2 from Lemma `ev`
(`MinimalSumsHypothesis S` for every finite set of primes `S`). Here Lemma `ev` is discharged by
`CandidateTrust.EvLink.minimalSums_of_evertse`.

CONDITIONAL on `EvertseInterface`, input (a) of Section `normal`. This module imports neither the
subspace provider nor the Matveev library. Assertions (a) and (c) need no input: they are
`CandidateI.Thin.Final.thin_ac_proved`.
-/

namespace CandidateTrust.Thin92

/-- **Theorem 9.2 (a), (b), (c)**, CONDITIONAL on Evertse's corollary. -/
theorem thin_of_evertse (h : CandidateTrust.EvertseInterface) : CandidateI.Thin.Final.Theorem92 :=
  CandidateI.Thin.Final.thin_of_ev
    fun S hS => CandidateTrust.EvLink.minimalSums_of_evertse h S hS

end CandidateTrust.Thin92
