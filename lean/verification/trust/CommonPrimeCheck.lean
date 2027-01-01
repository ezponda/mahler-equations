import CandidateI.CommonPrime
import trust.CutLib

/-!
# Closure check of `CandidateI.CommonPrime` (Article I, Section 8, "One common prime")

The `run_meta` block checks (`CandidateTrust.CutLib.checkUnion`) that the union of the closures of
`commonPrime_printed`, `commonPrime_printed_mem`, `strict_atPlace` and `haff_atPlace` contains no
constant of the subspace provider (modules `P.*`, `Q.*`, `Statements.EffectiveSubspaceProved`;
names `w546447.w765667`, `Check103.*`, `I4Descenso.arithmetic`), none of the Matveev library
(modules `Matveev.*`; `Port103.realQ`, `Port103.provider`), none of the modules of Lemma `ev`
(`ArticleOne.I4DescensoEv`, with `I4Descenso.fromSubspace`) and of the phase construction
(`ArticleOne.I4ContactoAnglePhase`, `ArticleOne.I4ContactoAngleFourierPhase`), and that each
theorem uses only the standard foundations. No declaration is added.
-/

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let names := #[``CandidateI.CommonPrime.commonPrime_printed,
    ``CandidateI.CommonPrime.commonPrime_printed_mem, ``CandidateI.CommonPrime.strict_atPlace,
    ``CandidateI.CommonPrime.haff_atPlace]
  let s1 ← checkUnion names [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic] [`P, `Q, `Statements.EffectiveSubspaceProved]
  let s2 ← checkUnion names
    [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ] [`Matveev]
  let s3 ← checkUnion names [`I4Descenso.fromSubspace]
    [`ArticleOne.I4DescensoEv, `ArticleOne.I4ContactoAnglePhase,
      `ArticleOne.I4ContactoAngleFourierPhase]
  logInfo m!"COMMONPRIME closures free of the provider ({s1}), of Matveev ({s2}) and of the modules of Lemma ev and of the phases ({s3}); standard foundations"
