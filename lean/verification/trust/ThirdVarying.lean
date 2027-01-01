import trust.CutMatveev
import trust.PrintedB
import ArticleOne.I4BaseLink

/-!
# Theorem A(3) at contracting complex embeddings, different prime sets

Theorem A(3) at a complex embedding `σ` with `0 < |σ α| < 1` (`Transport104.thirdAtEmbedding`) is
stated in the stable layer for one prime set `T` common to the list. Here each series may have its
own prime set `T_j` (`∃ T, PolynomialSolution T (f j)`): the equations are widened to the union
alphabet (`ArticleI.widenNe`, `ArticleI.widenAction`, as in `I4Base.varyingPolynomial`).

* `thirdAtEmbedding_varying`: proved, through the stable `Transport104.thirdAtEmbedding` (hence
  through the Matveev library, like the stable Theorem A(3)).
* `varying_of_printedInputB`: the same, CONDITIONAL on input (b) as printed
  (`CandidateTrust.PrintedInputB`), through `CandidateTrust.Baker.Transport104.thirdAtEmbedding`;
  the `run_meta` block checks that its closure contains no constant of the Matveev library.
-/

namespace CandidateTrust.ThirdVarying

open ArticleI

/-- The list widened to the union of the prime sets. -/
theorem widen_all {J : Type} [Fintype J] (f : J → Series)
    (sol : ∀ j, ∃ T, I4Base.PolynomialSolution T (f j)) :
    ∃ U : Alphabet, PrimeSet U ∧ ∀ j, I4Base.PolynomialSolution U (f j) := by
  classical
  choose T s using sol
  have ht := I4Base.unionPrime T (fun i => (s i).1)
  refine ⟨_, ht, fun i => ?_⟩
  obtain ⟨hi, z, P, hp, R, e⟩ := s i
  have sub := Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
  exact ⟨ht, z, _, widenNe sub hp, R, (widenAction hi ht sub P z).trans e⟩

/-- **Theorem A(3) at every contracting complex embedding, each series with its own prime set.**
Proved (through the Matveev library, as the stable Theorem A(3)). -/
theorem thirdAtEmbedding_varying (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) (lt : ‖σ α‖ < 1)
    {J : Type} [Fintype J] (f : J → Series) (sol : ∀ j, ∃ T, I4Base.PolynomialSolution T (f j)) :
    (∀ j, I4Descenso.Specialization.Converges σ (f j)) ∧
    I4Descenso.Specialization.RankAndIdeal σ f α
      (fun j => I4Descenso.Specialization.value σ (f j) (σ α)) ∧
    R1.functionalDegree f = (classRank f : Cardinal) := by
  obtain ⟨U, hU, solU⟩ := widen_all f sol
  exact Transport104.thirdAtEmbedding hU σ hα lt f solU

/-- The same, CONDITIONAL on input (b) as printed; no Matveev constant in its closure. -/
theorem varying_of_printedInputB (h : CandidateTrust.PrintedInputB)
    (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) (lt : ‖σ α‖ < 1)
    {J : Type} [Fintype J] (f : J → Series) (sol : ∀ j, ∃ T, I4Base.PolynomialSolution T (f j)) :
    (∀ j, I4Descenso.Specialization.Converges σ (f j)) ∧
    I4Descenso.Specialization.RankAndIdeal σ f α
      (fun j => I4Descenso.Specialization.value σ (f j) (σ α)) ∧
    R1.functionalDegree f = (classRank f : Cardinal) := by
  obtain ⟨U, hU, solU⟩ := widen_all f sol
  exact CandidateTrust.Baker.Transport104.thirdAtEmbedding
    (CandidateTrust.PrintedB.baker_of_printedInputB h) hU σ hα lt f solU

end CandidateTrust.ThirdVarying

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let s ← checkUnion #[``CandidateTrust.ThirdVarying.varying_of_printedInputB]
    [``Matveev.matveev_real, ``Matveev.matveev, ``Port103.provider, ``Port103.realQ] [`Matveev]
  logInfo m!"THIRDVARYING closure free of Matveev ({s})"
