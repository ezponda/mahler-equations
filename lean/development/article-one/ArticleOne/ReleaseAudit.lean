/-
Release audit for Article I (I-R8-rc4). For each declaration of the table in
`papers/I/verification/Scope.md` it prints one line:
  AUDIT <result> <declaration> axioms=[...] subspace=<yes|no> matveev=<yes|no> premise=<yes|no>
`subspace`: the dependency closure contains `w546447.w765667`, the effective subspace theorem of
project-11 (`EffectiveSubspace.Statement`). `matveev`: it contains `Matveev.matveev_real`.
`premise`: the type of the declaration mentions a Matveev premise (`MatveevRealQ`, `MatveevQ`,
`RealStatementAtQ`). `build.py audit` compares these lines with `expected/audit-summary.txt`.
-/
import ArticleOne.I4R4Final
import ArticleOne.I4BaseOperators
import ArticleOne.I4BaseMainPlace
import ArticleOne.I4BasePrimitiveScalar
import ArticleOne.I4BaseLiftCleared
import ArticleOne.I4BaseJetsR4
import ArticleOne.I4BaseFaceA1
import ArticleOne.I4ContactoA1Pure
import ArticleOne.I4ContactoFixedOrderByGrlex
import ArticleOne.I4ContactoFiniteLocal
import ArticleOne.I4ContactoLocalAtPlace
import ArticleOne.I4ContactoTwoPrimeLocal
import ArticleOne.I6bA2Marked
import ArticleOne.I6bA2Opening
import ArticleOne.R6bMarkedCheck
import ArticleOne.BArticle
import ArticleOne.BCorollary
import ArticleOne.Run102
import ArticleOne.Run102Lift
import ArticleOne.Run102Real
import ArticleOne.Run102Sparse
import ArticleOne.Run102Jets
import ArticleOne.Endpoints
import ArticleOne.InputB104
import ArticleOne.Transport104
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean Elab Command

def releaseTargets : List (String × Name) := [
  ("2.1(a)", `I4R4Final.functional), ("2.1(a)", `I4Base.Operators.functions),
  ("2.1(b)", `R6bMarkedCheck.marked), ("2.1(b)", `I6bA2.atPowerCondition),
  ("2.1(c)", `I4Base.Operators.onePlaceAt),
  ("2.3", `I4Base.PrimitiveSeeds.scalarCriterionOn), ("2.3", `ArticleI.scalarRational),
  ("2.3", `I4Base.PrimitiveSeeds.scalarFunctionalTranscendental),
  ("2.3-values", `I4Base.Run102.scalarValueTwoPrimes), ("2.3-values", `Port103.scalar),
  ("2.3-values", `I4Base.PrimitiveSeeds.scalarValue),
  ("2.5", `Port103.lift), ("2.5", `I4Base.uniformClearedLiftingAtOpeningOrMark),
  ("2.6", `Port103.homogeneous),
  ("2.7", `I4Base.Operators.eulerRankIdeal), ("2.7", `I4Base.Operators.ordinaryRankGenerators),
  ("2.7", `Port103.euler), ("2.7", `Port103.ordinary),
  ("2.8", `I4Base.PrintedFace.specializes), ("2.8", `I4Contacto.PureA1.specializesOfTwoPrimeSupport),
  ("5.1", `I4Contacto.fixedorderByGrlexMinors),
  ("6.3", `I4Contacto.Run102.pairconesComplex),
  ("8.1-finite", `I4Contacto.Angles.faceLocalFinite), ("8.1-finite", `I4Contacto.Effective.strictLocalFinite),
  ("8.1-place", `I4Contacto.Angles.faceLocalAtPlace), ("8.1-place", `I4Contacto.Effective.strictLocalAtPlace),
  ("8.1-place", `I4Contacto.Angles.twoPrimeLocalAtPlace),
  ("A(1)-place", `I4Contacto.Run102.firstAtPlace),
  ("A", `Port103.opening), ("A(1)", `I4R4Final.first), ("A(2)", `I6bA2.opening), ("A(3)", `Port103.third),
  ("A(3)-embedding", `Transport104.thirdAtEmbedding),
  ("B", `I6B.article_I_B), ("1.1", `I6B.corollary_1_1), ("14.1", `I6B.corollary_13_1),
  ("13.1", `Port103.sparse), ("13.1-measure", `Port103.measure),
  ("input-b", `InputB104.inputB)]

def closureOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut pending := #[root]
  let mut visited : NameSet := {}
  while h : pending.size > 0 do
    let next := pending[pending.size - 1]
    pending := pending.pop
    unless visited.contains next do
      visited := visited.insert next
      if let some info := env.find? next then
        for dep in info.getUsedConstantsAsSet do
          unless visited.contains dep do
            pending := pending.push dep
  return visited

def yesNo (b : Bool) : String := if b then "yes" else "no"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (label, n) in releaseTargets do
    let some info := env.find? n
      | logInfo s!"AUDIT {label} {n} missing"
    let axs ← collectAxioms n
    let axs := (axs.map toString).qsort (· < ·)
    let cl := closureOf env n
    let premise := info.type.getUsedConstants.any fun c =>
      c.components.getLast? ∈ [some `MatveevRealQ, some `MatveevQ, some `RealStatementAtQ]
    logInfo s!"AUDIT {label} {n} axioms={axs.toList} subspace={yesNo (cl.contains `w546447.w765667)} matveev={yesNo (cl.contains `Matveev.matveev_real)} premise={yesNo premise}"
