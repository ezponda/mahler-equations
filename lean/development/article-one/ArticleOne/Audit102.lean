import ArticleOne.Run102Real
import ArticleOne.Run102Sparse
import ArticleOne.Run102Jets
import ArticleOne.I4DispersaR4Consumer
import ArticleOne.I4BaseJetsR4
import ArticleOne.I4BasePrimitiveScalar
import ArticleOne.I4ContactoLocalAtPlace
import ArticleOne.I4ContactoTwoPrimeLocal
import ArticleOne.I4ContactoTwoPrimeSupport
import ArticleOne.I4ContactoA1Pure
import Lean.Util.FoldConsts

/-! Run 102: statements, axioms and dependency closure of every declaration used for item c. -/

open Lean Elab Command in
set_option maxHeartbeats 14000000 in
run_cmd do
  let env ← getEnv
  let watch : List Name := [`I4Descenso.arithmetic, `w546447.w765667,
    `I4ExternalInputs.MatveevRealQ, `I4ExternalInputs.matveevQ_of_realQ, `sorryAx]
  let roots : List Name := [`I4Contacto.Run102.firstAtPlace, `I4Contacto.Run102.pairconesComplex,
    `I4Base.Run102.scalarValueTwoPrimes, `I4Base.Run102.homogeneousLifting,
    `I4Base.Run102.homliftOfRealQ, `I4Base.Run102.liftdegreeOfRealQ,
    `I4Base.PrintedFace.specializes, `I4Contacto.Angles.twoPrimeLocalAtPlace,
    `I4Dispersa.R4.monomialSeed, `I4Dispersa.R4.measure, `I4Dispersa.R4.eulerJets,
    `I4Dispersa.R4.ordinaryJets, `I4R4Final.third, `I4R4Final.first,
    `I4Base.Run102.scalarValuePolynomial, `I4Dispersa.Run102.monomialSeedOfRealQ, `I4Base.Operators.Run102.eulerJetsOfRealQ, `I4Base.Operators.Run102.ordinaryJetsOfRealQ, `I4Contacto.Angles.twoPrimeFamilyOfAbsorbableRaysAtPlace, `I4Contacto.PureA1.specializesOfTwoPrimeSupport, `I4Base.PrimitiveSeeds.scalarCriterionOn, `I4Base.PrimitiveSeeds.scalarFunctionalTranscendental, `I4Base.PrimitiveSeeds.scalarValue, `I4Base.Operators.eulerRankIdeal, `I4Base.Operators.ordinaryRankGenerators, `I4Contacto.Angles.faceLocalAtPlace, `I4Contacto.Effective.strictLocalAtPlace]
  for root in roots do
    let mut pending := #[root]
    let mut visited : NameSet := {}
    while let some next := pending.back? do
      pending := pending.pop
      unless visited.contains next do
        let some info := env.find? next | throwError "Missing: {next}"
        visited := visited.insert next
        for dep in info.getUsedConstantsAsSet do
          unless visited.contains dep do
            pending := pending.push dep
    let hit := watch.filter visited.contains
    logInfo m!"{root}: {visited.toList.length} declarations; reaches {hit}"
