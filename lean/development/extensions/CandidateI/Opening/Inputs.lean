import CandidateI.Opening.Ordered
import CandidateI.Opening.ScalarRank
import trust.OnePlaceInputs
import trust.SparsePlaceInputs
import MahlerEquations.ArticleI.PublishedInputs

/-!
# Ordered factorizations and linear rank, on the published inputs

Three theorems of `CandidateI.Opening` whose proofs reach one of the two imported developments, with the published input as a
hypothesis instead. The statements after the hypothesis are the original ones (checked below by `example`).

* `ordered_independent_of_logarithmBound`: Section 1, "Ordered factorizations", on input (b), `LogarithmBound` of
  `MahlerEquations.ArticleI.PublishedInputs`.
* `scalar_linear_rank_of_evertse`, `lambert_linear_rank_of_evertse`: Section 13, remark after Theorem 13.4, on input (a), Evertse's
  theorem in the form of `trust/Interfaces.lean`.

The `run_meta` block fails unless the closures of the three theorems avoid the subspace provider and the Matveev development.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto
open I4Descenso (Place evaluationField)

noncomputable section
namespace CandidateI.Opening

/-- **Article I, Section 1, "Ordered factorizations"** (label `orderedfact`), second assertion: `ordered_independent` with input (b),
the lower bound for linear forms in logarithms of primes, as the hypothesis `b`. Difference: as in `ordered_independent`. -/
theorem ordered_independent_of_logarithmBound (b : MahlerEquations.ArticleI.LogarithmBound)
    {I : Type} [Fintype I] (S : I → Finset ℕ) (prime : ∀ i, ∀ p ∈ S i, p.Prime)
    (ne : ∀ i, (S i).Nonempty) (inj : Function.Injective S) {α : K} (nz : α ≠ 0) {E : Type} [Field E]
    [NumberField E] (v : Place E) (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (orderedSeries (S i)) (y i)) ∧
      AlgebraicIndependent K y := by
  classical
  intro _
  let T : Alphabet := Finset.univ.biUnion S
  have hT : PrimeSet T := fun p hp => by
    obtain ⟨i, -, h⟩ := Finset.mem_biUnion.mp hp
    exact prime i p h
  obtain ⟨B, reg, ind, eq⟩ := ordered_symbols hT S
    (fun i => Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) ne inj
  have sol (i : I) : I4Base.PolynomialSolution T (orderedSeries (S i)) := by
    rw [eq i]
    exact CandidateI.SparsePlace.pureSolution hT (reg i)
  have li : LinearIndependent K (cl ∘ fun i => orderedSeries (S i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c h i
    have zero : cl (∑ i, c i • orderedSeries (S i)) = 0 := by
      simpa only [map_sum, map_smul, Function.comp_apply] using h
    have rat : (∑ i, c i • orderedSeries (S i)) ∈ rational :=
      (Submodule.Quotient.mk_eq_zero rational).mp zero
    simp only [eq] at rat
    obtain ⟨P, hP⟩ := (CandidateI.SparsePlace.rational_iff hT B reg c).mp rat
    exact ind c P hP.symm i
  have h := CandidateTrust.SparsePlaceInputs.thirdAtPlace_of_baker
    (MahlerEquations.ArticleI.logarithmBound_iff.mp b) hT sol v φ nz lt
  exact ⟨_, h.1, independent_of_classes h.2.1 li⟩

section LinearRank
open I4Descenso I4Descenso.Mesh I4Descenso.Lambert Finset
open scoped Classical

/-- **Article I, Section 13, remark after Theorem 13.4**, lists with several types: `scalar_linear_rank` with input (a) as the
hypothesis `ev`, through Theorem 13.4. Difference: as in `scalar_linear_rank`. -/
theorem scalar_linear_rank_of_evertse (ev : CandidateTrust.EvertseInterface) {S : Alphabet} (hs : PrimeSet S) {I J : Type} [Fintype I] [Fintype J]
    (kind : I → Option BasisSeed) (sup : ∀ r, ((kind r).elim 0 BasisSeed.g).primeFactors ⊆ S)
    (distinct : Function.Injective kind) (c : J → I → ℕ → ℚ)
    (growth : ∀ m, ∃ p, (withWeights kind sup (c m)).WeightBound p) {b : ℤ} (hb : 2 ≤ |b|) :
    let x : J → ℂ := fun m => ∑ i, valueAt ((b : ℂ)⁻¹) (input (withWeights kind sup (c m)).columns i)
    Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℂ) (Set.range x))) =
      1 + Module.finrank ℚ (Submodule.span ℚ (Set.range fun m =>
        (finiteVectors {a : I × ℕ // 0 < a.2 ∧ a.2.primeFactors ⊆ S}).mkQ fun a => c m a.val.1 a.val.2)) := by
  intro x
  have pt : ((point b : ℚ) : ℂ) = (b : ℂ)⁻¹ := by
    rw [point]
    push_cast
    rfl
  have norm : ‖((point b : ℚ) : ℂ)‖ < 1 := by
    have h := pointRealNorm hb
    rw [← Complex.ofReal_ratCast, Complex.norm_real]
    exact h
  have mark := pointMark hb
  have sm (w : I → ℕ → ℚ) (hw : ∃ p, (withWeights kind sup w).WeightBound p) (i : I) :
      Summable (termAt ((point b : ℚ) : ℂ) (input (withWeights kind sup w).columns i)) := by
    obtain ⟨p, hp⟩ := hw
    obtain ⟨C, cost⟩ := inputCost (withWeights kind sup w) hp
    have h := BridgeDescent.summable_input (withWeights kind sup w) hp mark.ne_zero
      (.inl (NumberField.InfinitePlace.mk (Rat.castHom ℂ))) mark.inside.2 (Rat.castHom ℂ) (fun _ => rfl) i
    exact h.of_norm
  refine rank_of_criterion x _ fun l => ?_
  have value : ∑ m, (l m : ℂ) * x m =
      ∑ i, valueAt ((point b : ℚ) : ℂ) (input (withWeights kind sup (mix c l)).columns i) := by
    simp only [x, ← pt, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [valueAt, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun m _ => (sm (c m) (growth m) i).mul_left _]
    refine tsum_congr fun n => ?_
    simp only [termAt, coeff_input, mix]
    push_cast
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun m _ => ?_
    ring
  rw [value]
  have supports : (fun a : {a : I × ℕ // 0 < a.2 ∧ a.2.primeFactors ⊆ S} => ∑ m, l m * c m a.val.1 a.val.2) ∈
      finiteVectors _ ↔ ∀ i, (Scalar.supportedWeights (withWeights kind sup (mix c l)) i).Finite := by
    constructor
    · intro h i
      have h' : (Function.support fun a : {a : I × ℕ // 0 < a.2 ∧ a.2.primeFactors ⊆ S} =>
        ∑ m, l m * c m a.val.1 a.val.2).Finite := h
      refine (h'.image fun a => a.val.2).subset ?_
      rintro s ⟨pos, sub, ne⟩
      exact ⟨⟨(i, s), pos, sub⟩, ne, rfl⟩
    · intro h
      have u := Set.finite_iUnion fun i => (h i).image fun s => (i, s)
      refine Set.Finite.of_finite_image (f := Subtype.val) (u.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨⟨⟨i, s⟩, pos, sub⟩, ne, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, s, ⟨pos, sub, ne⟩, rfl⟩
  rw [supports]
  constructor
  · rintro ⟨q, hq⟩
    by_contra no
    push Not at no
    obtain ⟨p, hp⟩ := mix_bound kind sup growth l
    have tr := CandidateTrust.OnePlaceInputs.scalarcells_markOne_any_of_evertse ev hs (withWeights kind sup (mix c l)) hp distinct
      (no.imp fun _ h => h) (Rat.castHom ℂ) mark (pointGenerates b)
    have e : (Rat.castHom ℂ) (point b) = ((point b : ℚ) : ℂ) := rfl
    rw [e, ← hq] at tr
    exact tr (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q)
  · intro fin
    choose q hq using fun i => finite_rational kind sup norm (mix c l) i (fin i)
    refine ⟨∑ i, q i, ?_⟩
    rw [Rat.cast_sum]
    exact (sum_congr rfl fun i _ => hq i).symm

section Combination
variable {S : Finset ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem lambert_summable_of_evertse (ev : CandidateTrust.EvertseInterface) (hs : PrimeSet S) {b : ℤ} (hb : 2 ≤ |b|) {ω : Fib.mono S → ℤ} (growth : Growth ω) :
    Summable fun n : Fib.mono S => (ω n : ℝ) / ((b : ℝ) ^ n.val - 1) := by
  by_cases inf : (Function.support ω).Infinite
  · exact (CandidateTrust.Evertse.I4Descenso.Lambert.intBase ev hs b hb ω growth inf).1
  · refine summable_of_hasFiniteSupport ((Set.not_infinite.mp inf).subset fun n hn => ?_)
    intro h
    exact hn (by simp [h])

/-- `lambert_combination` with input (a) as the hypothesis `ev`. -/
theorem lambert_combination_of_evertse (ev : CandidateTrust.EvertseInterface) (hs : PrimeSet S) {b : ℤ} (hb : 2 ≤ |b|) {ω : I → Fib.mono S → ℤ}
    (growth : ∀ i, Growth (ω i)) (c : I → ℚ) :
    (∃ q : ℚ, (q : ℝ) = ∑ i, (c i : ℝ) * lambertSum b (ω i)) ↔
      (fun n => ∑ i, c i * (ω i n : ℚ)) ∈ finiteVectors (Fib.mono S) := by
  have value : ∑ i, (c i : ℝ) * lambertSum b (ω i) =
      ∑' n : Fib.mono S, ((∑ i, c i * (ω i n : ℚ) : ℚ) : ℝ) / ((b : ℝ) ^ n.val - 1) := by
    have h : ∀ i ∈ (Finset.univ : Finset I),
        Summable fun n : Fib.mono S => (c i : ℝ) * ((ω i n : ℝ) / ((b : ℝ) ^ n.val - 1)) :=
      fun i _ => (lambert_summable_of_evertse ev hs hb (growth i)).mul_left _
    simp only [lambertSum, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum h]
    refine tsum_congr fun n => ?_
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  constructor
  · rintro ⟨q, hq⟩
    by_contra inf
    have inf' : (Function.support fun n => ∑ i, c i * (ω i n : ℚ)).Infinite := inf
    obtain ⟨D, D0, e, he⟩ := common_denominator c
    have scale (n : Fib.mono S) : ((∑ i, e i * ω i n : ℤ) : ℚ) = D * ∑ i, c i * (ω i n : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [he i, mul_assoc]
    have big : (Function.support fun n => ∑ i, e i * ω i n).Infinite := by
      refine inf'.mono fun n hn => Function.mem_support.mpr fun h => Function.mem_support.mp hn ?_
      have s := scale n
      rw [h, Int.cast_zero] at s
      exact (mul_eq_zero.mp s.symm).resolve_left (Nat.cast_ne_zero.mpr D0)
    have tr := (CandidateTrust.Evertse.I4Descenso.Lambert.intBase ev hs b hb _ (growth_sum growth e) big).2
    have eq : (∑' n : Fib.mono S, ((∑ i, e i * ω i n : ℤ) : ℝ) / ((b : ℝ) ^ n.val - 1)) =
        algebraMap ℚ ℝ (D * q) := by
      have t (n : Fib.mono S) : ((∑ i, e i * ω i n : ℤ) : ℝ) / ((b : ℝ) ^ n.val - 1) =
          (D : ℝ) * (((∑ i, c i * (ω i n : ℚ) : ℚ) : ℝ) / ((b : ℝ) ^ n.val - 1)) := by
        have s := congrArg (fun x : ℚ => (x : ℝ)) (scale n)
        simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at s
        rw [s, mul_div_assoc]
      rw [tsum_congr t, tsum_mul_left, ← value, ← hq, eq_ratCast, Rat.cast_mul, Rat.cast_natCast]
    rw [eq] at tr
    exact tr (isAlgebraic_algebraMap _)
  · intro fin
    have fin' : (Function.support fun n => ∑ i, c i * (ω i n : ℚ)).Finite := fin
    refine ⟨∑ n ∈ fin'.toFinset, (∑ i, c i * (ω i n : ℚ)) / ((b : ℚ) ^ n.val - 1), ?_⟩
    rw [value, tsum_eq_sum (s := fin'.toFinset) fun n hn => by
      have z : ∑ i, c i * (ω i n : ℚ) = 0 := by simpa using hn
      rw [z, Rat.cast_zero, zero_div]]
    push_cast
    rfl

end Combination

/-- **Article I, Section 13, remark after Theorem 13.4**, the sums `∑ ω(s)/(b^s - 1)`: `lambert_linear_rank` with input (a) as the
hypothesis `ev`, through Theorem 13.4. Difference: as in `lambert_linear_rank`. -/
theorem lambert_linear_rank_of_evertse (ev : CandidateTrust.EvertseInterface) {S : Finset ℕ} {I : Type} [Fintype I]
    (hs : PrimeSet S) {b : ℤ} (hb : 2 ≤ |b|) {ω : I → Fib.mono S → ℤ}
    (growth : ∀ i, Growth (ω i)) :
    Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun i => lambertSum b (ω i)))) =
      1 + Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun i => (finiteVectors (Fib.mono S)).mkQ fun n => (ω i n : ℚ))) := by
  let x : I → ℝ := fun i => lambertSum b (ω i)
  have h := rank_of_criterion (fun i => (x i : ℂ)) (fun i n => (ω i n : ℚ)) fun c => by
    rw [← lambert_combination_of_evertse ev hs hb growth c]
    refine exists_congr fun q => ?_
    rw [← Complex.ofReal_inj]
    push_cast
    rfl
  rw [← h]
  let f : ℝ →ₗ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom.toLinearMap
  have inj : Function.Injective f := Complex.ofReal_injective
  rw [(Submodule.equivMapOfInjective f inj _).finrank_eq, Submodule.map_span, Set.image_insert_eq, ← Set.range_comp]
  have one : f 1 = 1 := Complex.ofReal_one
  rw [one]
  rfl

end LinearRank

/-! The statements after the hypothesis are those of the original theorems. -/

example (b : MahlerEquations.ArticleI.LogarithmBound) : type_of% @ordered_independent :=
  @ordered_independent_of_logarithmBound b

example (ev : CandidateTrust.EvertseInterface) : type_of% @scalar_linear_rank :=
  @scalar_linear_rank_of_evertse ev

example (ev : CandidateTrust.EvertseInterface) : type_of% @lambert_linear_rank :=
  @lambert_linear_rank_of_evertse ev

end CandidateI.Opening
end

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateI.Opening.ordered_independent_of_logarithmBound,
      ``CandidateI.Opening.scalar_linear_rank_of_evertse, ``CandidateI.Opening.lambert_linear_rank_of_evertse]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `ArticleI.Manuscript.reciprocalWithReleasedProvider,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"Ordered factorizations and linear rank: closures free of the provider and of Matveev (union {size})"
