import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoScalarCells
import ArticleOne.I4DescensoLambertBase

/-!
# Theorems 10.1 (`descent`) and 13.4 (`scalarcells`) for every set of primes

Article I, `band.tex` (Theorem `descent`) and `product.tex` (Theorem `scalarcells`). The stable
statements `I4Descenso.bandIndependence`, `I4Descenso.shortMeasure` (through `Parameters`) and
`I4Descenso.Scalar.scalarcells`, `scalarcells_markOne` require `2 ≤ |S|` (`many`). Enlarging `S`
to `S' ⊇ S` (`widen`: same types, weights set to zero off `M_S`) changes neither the series
`F_i` (`input_widen`), nor the weight bounds (`weightBound_widen`), nor the band rank
(`bandRank_widen`), nor the supports (`supportedWeights_widen`). So the statements hold for every
set of primes, `|S| = 1` included, and for every enlargement `S' ⊇ S` of the alphabet.
Difference (measure part): the exponent `Bands.exponent η ρ D` is that of parameters for the
enlarged alphabet `insert 3 (insert 2 S)` (`Parameters` with its cardinality), not the printed
`η = κ/(8|S|)`, whenever `{2,3} ⊄ S`; the existence of `C_D` is as printed. For `|S| ≥ 2` the stable
`I4Descenso.shortMeasure` has the printed constants; for every `S` they are in
`CandidateI.DescentMeasure` (`shortMeasure_printed`).
Difference (Theorem 10.1): in this file the integral basis of the seeds of each conductor is the one
fixed by `chosenSeeds` (a choice), while the article allows any `K`-basis with integral entries, and
the band condition depends on the basis. The statements for every choice of the bases
are in `CandidateI.AnyBasis.Descent`, from the proofs of this file.
Difference: independence is over the number field `K ∋ α`, not over `ℚ̄` (equivalent, since `ℚ̄/K` is
algebraic); `scalarcells_any` assumes only that some place contracts `α` (weaker than printed).
The values are `tsum`s; their absolute convergence is `summable_input` in `CandidateI.DescentMeasure`.
The Lambert example of Theorem 13.4 is `I4Descenso.Lambert.intBase`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Descenso NumberField Finset Filter Real Mesh PowerSeries
open scoped Classical

namespace CandidateI.BridgeDescent
noncomputable section

variable {S S' : Alphabet} {I : Type}

/-- The data `A` over a larger alphabet: same types, weights zero off `M_S`. -/
def widen (A : Data S I) (S' : Alphabet) (sub : S ⊆ S') : Data S' I where
  kind := A.kind
  c r s := if s.primeFactors ⊆ S then A.c r s else 0
  supported r := (A.supported r).trans sub

theorem widen_c (A : Data S I) (sub : S ⊆ S') {s : ℕ} (hs : s.primeFactors ⊆ S) (r : I) :
    (widen A S' sub).c r s = A.c r s := by
  simp only [widen, hs, ↓reduceIte]

theorem widen_c_zero (A : Data S I) (sub : S ⊆ S') {s : ℕ} (hs : ¬ s.primeFactors ⊆ S) (r : I) :
    (widen A S' sub).c r s = 0 := by
  simp only [widen, hs, ↓reduceIte]

theorem mem_allowed {T : Alphabet} {n s : ℕ} :
    s ∈ Plan.allowed T n ↔ s ∈ Finset.range (n + 1) ∧ 0 < s ∧ s.primeFactors ⊆ T := by
  unfold Plan.allowed
  rw [Finset.mem_filter]

/-- The series do not change. -/
theorem input_widen (A : Data S I) (sub : S ⊆ S') :
    input (widen A S' sub).columns = input A.columns := by
  funext i
  ext n
  simp only [input, PowerSeries.coeff_mk]
  have hsub : Plan.allowed S n ⊆ Plan.allowed S' n := fun s hs => by
    rw [mem_allowed] at hs ⊢
    exact ⟨hs.1, hs.2.1, hs.2.2.trans sub⟩
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hS : s.primeFactors ⊆ S := (mem_allowed.mp hs).2.2
    have hpsi : (widen A S' sub).columns.psi i s = A.columns.psi i s := by
      funext t
      simp only [Data.columns, widen_c A sub hS]
      rfl
    have hf : (widen A S' sub).columns.f i = A.columns.f i := rfl
    have ho : (widen A S' sub).columns.order i = A.columns.order i := rfl
    simp only [inputSeed, hpsi, hf, ho]
  · intro s hs' hs
    have hS : ¬ s.primeFactors ⊆ S := fun h => hs (mem_allowed.mpr
      ⟨(mem_allowed.mp hs').1, (mem_allowed.mp hs').2.1, h⟩)
    have hpsi : (widen A S' sub).columns.psi i s = fun _ => 0 := by
      funext t
      simp only [Data.columns, widen_c_zero A sub hS, zero_mul]
    simp only [inputSeed, hpsi]
    split_ifs
    · simp
    · simp [periodic]

theorem weightBound_widen (A : Data S I) (sub : S ⊆ S') {p : ℕ} (h : A.WeightBound p) :
    (widen A S' sub).WeightBound p := by
  intro X
  obtain ⟨d, dpos, dle, hd⟩ := h X
  refine ⟨d, dpos, dle, fun i s hs => ?_⟩
  by_cases hS : s.primeFactors ⊆ S
  · rw [widen_c A sub hS]
    exact hd i s (mem_allowed.mpr ⟨(mem_allowed.mp hs).1, (mem_allowed.mp hs).2.1, hS⟩)
  · rw [widen_c_zero A sub hS]
    exact ⟨by rw [abs_zero]; positivity, 0, by simp⟩

theorem bandRank_widen (A : Data S I) (sub : S ⊆ S') {T U : ℝ}
    (h : A.bandRank (logBand S T U)) : (widen A S' sub).bandRank (logBand S' T U) := by
  intro z
  refine eq_top_iff.mpr ((eq_top_iff.mp (h z)).trans (Submodule.span_mono ?_))
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q, ⟨hq.1, hq.2.1.trans sub, hq.2.2⟩, ?_⟩
  funext r
  exact widen_c A sub hq.2.1 r.val

theorem supportedWeights_widen [Fintype I] (A : Data S I) (sub : S ⊆ S') (i : I) :
    Scalar.supportedWeights (widen A S' sub) i = Scalar.supportedWeights A i := by
  ext Q
  simp only [Scalar.supportedWeights, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, -, hc⟩
    by_cases hS : Q.primeFactors ⊆ S
    · exact ⟨h0, hS, by rwa [widen_c A sub hS] at hc⟩
    · exact absurd (widen_c_zero A sub hS i) hc
  · rintro ⟨h0, hS, hc⟩
    exact ⟨h0, hS.trans sub, by rwa [widen_c A sub hS]⟩

theorem sub_alphabet (S : Alphabet) : S ⊆ Lambert.alphabet S := fun _ h =>
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)

variable {K : Type} [Field K] [NumberField K] {α : K}

/-- **Theorem 10.1 (`descent`), independence**, for every set of primes and the chosen integral
bases (see the header). -/
theorem bandIndependence_any [ExternalInput.Evertse] [Fintype I] [Nonempty I] {p : ℕ} (hs : PrimeSet S)
    (A : Data S I) (growth : A.WeightBound p) (ne : α ≠ 0)
    (v₀ : InfinitePlace K) (lt : v₀ α < 1) {B : ℝ} (bp : 1 < B)
    (rank : ∀ᶠ t : ℝ in atTop, A.bandRank (logBand S t (t ^ B))) :
    ∃ v : Place K, mag v α < 1 ∧
      (let _ := (completionEmbedding v).toAlgebra
       AlgebraicIndependent K (completedValue (input A.columns) α v)) := by
  obtain ⟨hs', many⟩ := Lambert.alphabetPrimes hs
  have := bandIndependence hs' many (widen A _ (sub_alphabet S))
    (weightBound_widen A _ growth) ne v₀ lt bp
    (rank.mono fun t ht => bandRank_widen A (sub_alphabet S) ht)
  rwa [input_widen] at this

/-- **Theorem 10.1 (`descent`), measure**, for every set of primes, with the parameters of the
enlarged alphabet and the chosen integral bases (see the header). -/
theorem shortMeasure_any [ExternalInput.Evertse] [Fintype I] [Nonempty I] {p D : ℕ} (hs : PrimeSet S) (dp : 0 < D)
    (A : Data S I) (growth : A.WeightBound p) (ne : α ≠ 0)
    (v₀ : InfinitePlace K) (lt : v₀ α < 1) {c : ℝ} (cp : 0 < c)
    (rank : ∀ᶠ t : ℝ in atTop, A.bandRank (logBand S t (t + c))) :
    ∃ ρ δ m η : ℝ, Parameters (Lambert.alphabet S).card D ρ δ m η ∧
      ∀ᶠ H : ℝ in atTop, ∀ P : MvPolynomial I ℤ, P ≠ 0 → P.totalDegree ≤ D → heightZ P ≤ H →
        ∃ v : Place K, mag v α < 1 ∧
          exp (-(H ^ Bands.exponent η ρ D)) < observed (input A.columns) P α v := by
  obtain ⟨hs', many⟩ := Lambert.alphabetPrimes hs
  obtain ⟨ρ, δ, m, η, h⟩ := parametersExist (Lambert.alphabet S).card D many
  refine ⟨ρ, δ, m, η, h, ?_⟩
  have := shortMeasure hs' h dp (widen A _ (sub_alphabet S)) (weightBound_widen A _ growth) ne
    v₀ lt cp (rank.mono fun t ht => bandRank_widen A (sub_alphabet S) ht)
  rwa [input_widen] at this

/-- **Theorem 13.4 (`scalarcells`)**, for every set of primes. -/
theorem scalarcells_any [ExternalInput.Evertse] [Fintype I] {p : ℕ} (hs : PrimeSet S)
    (A : Data S I) (growth : A.WeightBound p) (distinct : Function.Injective A.kind)
    (someInfinite : ∃ i, (Scalar.supportedWeights A i).Infinite)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ v : Place K, mag v α < 1 ∧ Transcendental ℚ (Scalar.scalarValue A α v) := by
  obtain ⟨hs', many⟩ := Lambert.alphabetPrimes hs
  have := Scalar.scalarcells hs' many (widen A _ (sub_alphabet S))
    (weightBound_widen A _ growth) distinct
    (by
      obtain ⟨i, hi⟩ := someInfinite
      exact ⟨i, by rwa [supportedWeights_widen]⟩) ne ex
  simpa only [Scalar.scalarValue, input_widen] using this

/-- **Theorem 13.4 (`scalarcells`), case (mark) with `e = 1`**, for every set of primes. -/
theorem scalarcells_markOne_any [ExternalInput.Evertse] [Fintype I] {p : ℕ} (hs : PrimeSet S)
    (A : Data S I) (growth : A.WeightBound p) (distinct : Function.Injective A.kind)
    (someInfinite : ∃ i, (Scalar.supportedWeights A i).Infinite)
    (ι : K →+* ℂ) (mark : Mark.Condition ι α 1) (gen : IntermediateField.adjoin ℚ {α} = ⊤) :
    Transcendental ℚ (∑ i, valueAt (ι α) (input A.columns i)) := by
  obtain ⟨hs', many⟩ := Lambert.alphabetPrimes hs
  have := Scalar.scalarcells_markOne hs' many (widen A _ (sub_alphabet S))
    (weightBound_widen A _ growth) distinct
    (by
      obtain ⟨i, hi⟩ := someInfinite
      exact ⟨i, by rwa [supportedWeights_widen]⟩) ι mark gen
  rwa [input_widen] at this

/-- **Theorem 13.4, enlargement of `S`**: the data over `S` and over any larger set of primes
`S'` give the same series, the same weight bounds and the same supports, so the conclusion is the
same for `A` and for `widen A S'`. -/
theorem scalarcells_widen [ExternalInput.Evertse] [Fintype I] {p : ℕ} (hs' : PrimeSet S') (sub : S ⊆ S')
    (A : Data S I) (growth : A.WeightBound p) (distinct : Function.Injective A.kind)
    (someInfinite : ∃ i, (Scalar.supportedWeights A i).Infinite)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ v : Place K, mag v α < 1 ∧ Transcendental ℚ (Scalar.scalarValue (widen A S' sub) α v) := by
  refine scalarcells_any hs' (widen A S' sub) (weightBound_widen A sub growth) distinct ?_ ne ex
  obtain ⟨i, hi⟩ := someInfinite
  exact ⟨i, by rwa [supportedWeights_widen]⟩

end
end CandidateI.BridgeDescent
