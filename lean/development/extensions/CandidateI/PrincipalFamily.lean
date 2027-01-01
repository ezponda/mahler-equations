import CandidateI.PrincipalNotation
import CandidateI.LambertForm
import CandidateI.Thin.ConsBase
import ArticleOne.I4BaseFaceFunctional
import ArticleOne.BCorollary

/-!
# From the family `𝓕` to symbols, and convergence, for `CandidateI.Principal`

* `symbols`: every finite list in `𝓕`, given by equations on varying sets of primes, is a list `F_{B_i}`
  over one alphabet that contains the primes of the conductors.
* `rankOfFamily`: the functional degree of such a list is the dimension of the span of its classes.
* `finiteTrace`: assertion (a) of Theorem 9.2 in the form of Theorem A.
* `action_coefficients`: the coefficients of `F_B`.
* `valuationSum`, `monomialSum`, `lambertSum`, `lambertSum_half`, `symbolSum`, `symbolSum_field`: the series
  in the statements of Corollaries 1.1, 1.2 and 14.4 and of Theorem 14.1 converge absolutely.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField
open I4Base.Operators (action)
open CandidateI.Thin.Final (trace)
open scoped Classical

noncomputable section
namespace CandidateI.PrincipalFamily

/-! ### Lists of `𝓕` -/

section Family
variable {I : Type} [Fintype I]

/-- The solutions of a list, over the union of the sets of primes. -/
theorem solutionsOnUnion (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    PrimeSet (Finset.univ.biUnion S) ∧ ∀ i, SolutionOn (Finset.univ.biUnion S) (f i) := by
  have hU : PrimeSet (Finset.univ.biUnion S) := fun p hp => by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hp
    exact hS i p h
  refine ⟨hU, fun i => ?_⟩
  have sub : S i ⊆ Finset.univ.biUnion S := Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
  exact ⟨hU, hf i, widen sub (P i), widenNe sub (hP i), by
    rw [widenAction (hS i) hU sub _ (hf i), equation i]; exact hR i⟩

theorem rankOfFamily (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    R1.functionalDegree f = (classRank f : Cardinal) := by
  obtain ⟨hU, sol⟩ := solutionsOnUnion S hS f R P hP hf hR equation
  exact PrintedFace.functionalDegree hU sol

theorem symbols (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    ∃ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      (∀ i, S i ⊆ T) ∧ (∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ T) ∧
      (∀ i j, RegularOperator T (B i j)) ∧ ∀ i, f i = action hT (B i) := by
  obtain ⟨hU, sol⟩ := solutionsOnUnion S hS f R P hP hf hR equation
  obtain ⟨T₀, L, h₀, Q, A, ht₀, hQ, eqs⟩ := familyExpression hU sol
  -- add the primes of the conductors
  let C : Alphabet := L.biUnion I4Descenso.PrintedRotation.labelPrimes
  have hC : PrimeSet C := fun p hp => by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hp
    exact I4Descenso.PrintedRotation.labelPrimes_prime a p ha
  have hT : PrimeSet (T₀ ∪ C) := primeUnion ht₀ hC
  have sub : T₀ ⊆ T₀ ∪ C := Finset.subset_union_left
  have nz : widen sub (widen h₀ Q) ≠ 0 :=
    widenNe sub (widenNe h₀ fun z => hQ (by rw [z, map_zero]))
  have eqs' (i : I) : applyOp (T₀ ∪ C) (widen sub (widen h₀ Q)) (f i) =
      expression (T₀ ∪ C) L (raiseVector sub L (A i)) := by
    rw [widenAction ht₀ hT sub _ (hf i), eqs i,
      raiseExpression ht₀ hT sub (Finset.Subset.refl L)]
  choose B reg act using fun i =>
    (PrimitiveSeeds.scalarForm hT nz (raiseVector sub L (A i)) (f i)).mp ⟨hf i, eqs' i⟩
  refine ⟨T₀ ∪ C, hT, L, B, fun i => ?_, fun h mem => ?_, fun i j => (reg i j).1, act⟩
  · exact (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)).trans (h₀.trans sub)
  · exact (Finset.subset_biUnion_of_mem I4Descenso.PrintedRotation.labelPrimes mem).trans Finset.subset_union_right

theorem finiteTrace {T : Alphabet} (hT : PrimeSet T) {L : Labels} (B : I → L → RowRing T)
    (reg : ∀ i j, RegularOperator T (B i j)) (p : ℕ) (hp : p.Prime)
    (finite_trace : (trace B p).Finite) (α : K) (nz : α ≠ 0) {E : Type} [Field E] [NumberField E]
    (v : Place E) (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (action hT (B i)) (values51 φ α (fun i => action hT (B i)) i)) ∧
      Specialization.RankAndIdeal φ (fun i => action hT (B i)) α
        (values51 φ α fun i => action hT (B i)) := by
  have vals := Thin.Final.values_exist hT B reg φ lt
  exact ⟨vals, Thin.Cons.rankAndIdeal_of_partA hT B reg φ α _
    (Thin.Final.thin_ac_proved T hT L I B reg p hp finite_trace E v φ α nz lt _ vals).1⟩

end Family

/-! ### The coefficients of `F_B` -/

/-- `F_B = ∑_{Θ, a} [X^a]B_Θ · Θ(z^{s(a)})`: for each `n` only finitely many `a` contribute to the
coefficient of `z^n`, and it is their sum. -/
theorem action_coefficients {S : Alphabet} (hS : PrimeSet S) {L : Labels} (B : L → RowRing S)
    (n : ℕ) :
    PowerSeries.coeff n (action hS B) =
      ∑ Θ : L, ∑ᶠ a : S →₀ ℕ, MvPowerSeries.coeff a (B Θ) *
        PowerSeries.coeff n (V (index S a) (basisSeed Θ.val)) := by
  rw [Operators.action, map_sum]
  refine Finset.sum_congr rfl fun Θ _ => ?_
  rw [operateRow_read hS _ (basisZero _)]
  refine (finsum_eq_sum_of_support_subset _ fun a ha => ?_).symm
  by_contra out
  have big : n < index S a := by
    simpa [operatorTerms] using out
  refine ha ?_
  have zero : PowerSeries.coeff n (V (index S a) (basisSeed Θ.val)) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [V, basisZero]
    · have nd : ¬ index S a ∣ n := fun d => (Nat.le_of_dvd pos d).not_gt big
      simp [V, nd]
  change _ * _ = (0 : K)
  rw [zero, mul_zero]

/-! ### Convergence -/

theorem valuationSum {S : Alphabet} (hS : PrimeSet S) (P : MvPolynomial S K) {α : K} (nz : α ≠ 0)
    (lt : ‖embed α‖ < 1) :
    Summable fun n : ℕ => if n = 0 then 0 else
      embed (eval (fun p : S => (n.factorization p : K)) P) * embed α ^ n := by
  have h := ((I6B.plain_specializes hS (fun _ : Unit => P) ⟨nz, lt⟩).1 () (embed α) lt).of_norm
  refine h.congr fun n => ?_
  by_cases z : n = 0 <;> simp [term, Valuation.valuationSeries, z]

theorem monomialSum (e : ℕ →₀ ℕ) (primes : ∀ p ∈ e.support, p.Prime) {α : K} (nz : α ≠ 0)
    (lt : ‖embed α‖ < 1) :
    Summable fun n : ℕ => if n = 0 then 0 else
      embed (e.prod fun p k => (n.factorization p : K) ^ k) * embed α ^ n := by
  refine (valuationSum (S := e.support) primes (∏ p : e.support, X p ^ e p) nz lt).congr
    fun n => ?_
  have same : eval (fun p : e.support => (n.factorization p : K)) (∏ p : e.support, X p ^ e p) =
      e.prod fun p k => (n.factorization p : K) ^ k := by
    rw [map_prod, Finsupp.prod,
      ← Finset.prod_coe_sort e.support fun p => (n.factorization p : K) ^ e p]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_pow, eval_X]
  rw [same]

theorem lambertSum (S : Finset ℕ) {z : ℂ} (lt : ‖z‖ < 1) :
    Summable fun d : ℕ => if d ∈ Nat.factoredNumbers S then z ^ d / (1 - z ^ d) else 0 :=
  (LambertForm.hasSum_lambert S lt).summable

theorem lambertSum_half (S : Finset ℕ) :
    Summable fun d : ℕ => if d ∈ Nat.factoredNumbers S then 1 / ((2 : ℝ) ^ d - 1) else 0 := by
  refine Complex.summable_ofReal.mp ((lambertSum S (z := 1 / 2) (by norm_num)).congr fun d => ?_)
  split_ifs with h
  · exact (LambertForm.half_term (Nat.ne_zero_of_mem_factoredNumbers h)).symm
  · simp

/-- A symbol with coefficients in a field `E`, embedded in `K` by `j`. -/
theorem symbolSum_field {S : Alphabet} (hS : PrimeSet S) {E : Type} [Field E] (j : E →+* K)
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {b : MvPowerSeries S E}
    (reg : ∃ N D : MvPolynomial S E, D.coeff 0 = 1 ∧ (D : MvPowerSeries S E) * b = N) {α : E}
    (lt : ‖φ (j α)‖ < 1) :
    Summable fun a : S →₀ ℕ =>
      ‖φ.comp j (MvPowerSeries.coeff a b) * φ.comp j α ^ index S a‖ := by
  obtain ⟨N, D, one, eq⟩ := reg
  have cast (Q : MvPolynomial S E) : ((MvPolynomial.map j Q : MvPolynomial S K) : RowRing S) =
      MvPowerSeries.map j (Q : MvPowerSeries S E) := by
    ext a
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map,
      MvPolynomial.coeff_coe]
  have regular : RegularOperator S (MvPowerSeries.map j b) := by
    refine ⟨MvPolynomial.map j N, MvPolynomial.map j D, ?_, ?_⟩
    · rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_map, one, map_one]
    · rw [cast, cast, ← map_mul, eq]
  exact (SparsePlace.symbolValue_absolute hS regular lt).congr fun a => by
    rw [MvPowerSeries.coeff_map]; rfl

theorem symbolSum {S : Alphabet} (hS : PrimeSet S) {F : Type} [NormedField F] [CompleteSpace F]
    (φ : K →+* F) {b : RowRing S} (reg : RegularOperator S b) {α : K} (lt : ‖φ α‖ < 1) :
    Summable fun a : S →₀ ℕ => ‖φ (MvPowerSeries.coeff a b) * φ α ^ index S a‖ :=
  SparsePlace.symbolValue_absolute hS reg lt

/-- Every embedding of a number field in `ℂ` factors through `K`. -/
theorem factor {E : Type} [Field E] [NumberField E] (τ : E →+* ℂ) :
    ∃ j : E →+* K, embed.comp j = τ := by
  refine ⟨τ.codRestrict (algebraicClosure ℚ ℂ) fun x => mem_algebraicClosure_iff.mpr ?_,
    RingHom.ext fun _ => rfl⟩
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map τ.toRatAlgHom).isAlgebraic

end CandidateI.PrincipalFamily
end
