import trust.PrintedB
import trust.CutLib
import ArticleOne.I4BaseNoRelation
import ArticleOne.I4BaseArticleR4

/-!
# The premise `LogInput S` from input (b) as printed

`I4Base.First.noRelation` (§13, "the first coefficient", row `I:sparsesec:first`) takes
`logs : I4Dispersa.LogInput S`, which the stable layer supplies from the Matveev library
(`I4Dispersa.logInput_fromMatveevQ`). Here `LogInput S` is derived for every finite set of primes
from `CandidateTrust.BakerInterface`, hence from `CandidateTrust.PrintedInputB` (input (b) exactly as
printed). Consequences:

* `noRelation_of_printedInputB`: `noRelation` with `logs` discharged;
* `sparse_of_printedInputB` and `third_of_printedInputB`: the sparse independence and Theorem A(3)
  (`I4Base.A3`, the premise of `I4Base.thirdSpecializes` / `I4Base.varyingPolynomial` in row
  `I:sparsesec:01`; the stable layer uses `Port103.third`, proved through `Port103.realQ`) from the
  printed input (b), through `I4Base.sparseOfLogs` / `I4Base.thirdOfLogs`.

All CONDITIONAL on `PrintedInputB` (or `BakerInterface`). The `run_meta` block checks that their
closures, and that of `I4Base.First.Box.main` (which has no logarithmic premise), contain no
constant of the Matveev library or of the subspace provider.
-/

namespace CandidateTrust.LogLink

open ArticleI I4Dispersa

/-- `LogInput S` for every finite set of primes, CONDITIONAL on `BakerInterface`. -/
theorem logInput_of_baker (baker : CandidateTrust.BakerInterface) {S : Alphabet}
    (hs : PrimeSet S) : LogInput S := by
  obtain ⟨A, X, hA, h⟩ := baker S (fun p hp => (hs p hp).two_le)
  exact ⟨A, X, hA, (externalLogs_iff_linearLogs S A X).mp h⟩

/-- `AllPrimeLogs`, CONDITIONAL on input (b) as printed. -/
theorem allPrimeLogs_of_printedInputB (h : CandidateTrust.PrintedInputB) : I4Base.AllPrimeLogs :=
  fun _ hs => logInput_of_baker (CandidateTrust.PrintedB.baker_of_printedInputB h) hs

/-- The sparse independence (13.1, independent case), CONDITIONAL on input (b) as printed. -/
theorem sparse_of_printedInputB (h : CandidateTrust.PrintedInputB) : I4Base.SparseIndependence :=
  I4Base.sparseOfLogs (allPrimeLogs_of_printedInputB h)

/-- Theorem A(3) (`I4Base.A3`), CONDITIONAL on input (b) as printed. -/
theorem third_of_printedInputB (h : CandidateTrust.PrintedInputB) : I4Base.A3 :=
  I4Base.thirdOfLogs (allPrimeLogs_of_printedInputB h)

section
open I4Base.Reduction MvPolynomial
variable {K J : Type} [Field K] [NumberField K] [Fintype J] [Nonempty J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {τ : K →+* ℂ} {α : K}

/-- `I4Base.First.noRelation` with its premise `logs` discharged, CONDITIONAL on input (b) as
printed. -/
theorem noRelation_of_printedInputB (h : CandidateTrust.PrintedInputB) (w : Model B)
    (hs : PrimeSet S) (ind : IndependentClasses B) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → K)
    (F : MvPolynomial J K) (ne : F ≠ 0) : eval₂Hom τ (xi B τ α β) F ≠ 0 :=
  I4Base.First.noRelation w hs (allPrimeLogs_of_printedInputB h S hs) ind nz disc β F ne

end

end CandidateTrust.LogLink

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let names := #[``CandidateTrust.LogLink.noRelation_of_printedInputB,
    ``CandidateTrust.LogLink.third_of_printedInputB, ``CandidateTrust.LogLink.sparse_of_printedInputB,
    ``I4Base.First.Box.main]
  let s1 ← checkUnion names
    [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ] [`Matveev]
  let s2 ← checkUnion names [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic] [`P, `Q, `Statements.EffectiveSubspaceProved]
  logInfo m!"LOGLINK closures free of Matveev ({s1}) and of the provider ({s2})"
