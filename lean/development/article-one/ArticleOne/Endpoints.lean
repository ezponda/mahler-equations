/-
Port103: closed forms of the Article I declarations that took Matveev's bound as a premise.
Source: research/c3/runs/103-codex-external-inputs/lean/Endpoints.lean (Codex, run 103), commit fbcfe93,
with the audit commands removed. The statements and proofs below are unchanged.
`Matveev.matveev_real` comes from Javier Cobos del Alamo's lean-matveev-theorem, tag v0.1.0
(commit 4ecdc9f1dc6bac40a7f61ca41f620b176704e550, Apache-2.0), ported to Lean 4.34.1 by port.patch
and CompatSum.lean (see PROVENANCE.md).
-/
import ArticleOne.Run102Real
import ArticleOne.Run102Sparse
import ArticleOne.Run102Jets
import ArticleOne.I6bA2Opening
import Matveev.Statement

open ArticleI I4ExternalInputs
namespace Port103

theorem provider : RealStatementAtQ := by
  intro σ n hn x hx b A hA B hB nz
  exact Matveev.matveev_real σ hn x hx b A hA B hB nz

theorem realQ : MatveevRealQ := realQ_of_statement provider
theorem third : I4Base.A3 := I4R4Final.third realQ

theorem scalar {S : Alphabet} {L : Labels} {g : Series} {α : K} :
    type_of% (@I4Base.Run102.scalarValuePolynomial S L g α realQ) :=
  @I4Base.Run102.scalarValuePolynomial S L g α realQ

theorem sparse {S : Alphabet} {I : Type} [Fintype I] :
    type_of% (@I4Dispersa.Run102.monomialSeedOfRealQ S I _ realQ) :=
  @I4Dispersa.Run102.monomialSeedOfRealQ S I _ realQ

theorem measure {F I : Type} [Field F] [NumberField F] [Fintype I] {S : Alphabet} :
    type_of% (@I4Dispersa.R4.measure F I _ _ _ S realQ) :=
  @I4Dispersa.R4.measure F I _ _ _ S realQ

theorem euler {S : Alphabet} {L : Labels} {I : Type} [Fintype I] :
    type_of% (@I4Base.Operators.Run102.eulerJetsOfRealQ S L I _ realQ) :=
  @I4Base.Operators.Run102.eulerJetsOfRealQ S L I _ realQ

theorem ordinary {S : Alphabet} {L : Labels} {I : Type} [Fintype I] :
    type_of% (@I4Base.Operators.Run102.ordinaryJetsOfRealQ S L I _ realQ) :=
  @I4Base.Operators.Run102.ordinaryJetsOfRealQ S L I _ realQ

theorem lift : type_of% (@I4Base.Run102.liftdegreeOfRealQ realQ) :=
  @I4Base.Run102.liftdegreeOfRealQ realQ

theorem homogeneous : type_of% (@I4Base.Run102.homliftOfRealQ realQ) :=
  @I4Base.Run102.homliftOfRealQ realQ

theorem opening : type_of% (@I6bA2.opening realQ) := I6bA2.opening realQ
end Port103
