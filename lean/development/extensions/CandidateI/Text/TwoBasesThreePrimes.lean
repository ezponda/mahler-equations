import CandidateI.Trace.ThreeBases
import CandidateI.Printed.JetsPrinted
import CandidateI.Printed.FaceExamples
import CandidateI.Printed.Mark
import CandidateI.Values.Contracting
import CandidateI.Opening.Divisors

/-!
# Article I, the series `F_{2,15}`: two bases involving three primes

`F_{2,15}` is the solution of `F(z) - F(z²) - F(z¹⁵) = z/(1 - z)` with `F(0) = 0` (`IsF215`).

* Section 8, the paragraph "Two bases involving three primes": `exists_unique`, `symbol`, `support`, `transcendental_two_thirds`, `mark_fails`,
  `divides`, `not_polynomial`, `limiting_support`, `region`, `no_strict_cover`, `no_face`.
* Section 16, the example after Corollary 16.2: `values`, `hundred_values`, `jointly_independent`.

The symbol of `F_{2,15}` over `S = {2, 3, 5}` has the single entry `1/(1 - X_2 - X_3X_5)`, at the seed `z/(1 - z)`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset NumberField
open I4Base (PolynomialSolution extra encode)
open I4Base.Operators (action)
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Powers
open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover
open CandidateI.Printed (PisotSalem)
open CandidateI.Printed.FirstPowers (JetConclusion PrintedJets ordinary)
open scoped Classical

noncomputable section
namespace CandidateI.Text.TwoBasesThreePrimes

/-- `F` is the solution `F_{2,15}`: `F(0) = 0` and `F - V_2 F - V_15 F = z/(1 - z)`. -/
def IsF215 (F : Series) : Prop :=
  PowerSeries.constantCoeff F = 0 ∧ F - V 2 F - V 15 F = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹

/-- The exponent vectors of `2` and of `15`. -/
def exponents : Fin 2 → three →₀ ℕ := ![Finsupp.single p2 1, Finsupp.single p3 1 + Finsupp.single p5 1]

/-- The polynomial `1 - X_2 - X_3X_5`. -/
def operator : MvPolynomial three K := 1 - X p2 - X p3 * X p5

/-- The entry `1/(1 - X_2 - X_3X_5)`, expanded at the origin. -/
def entry : RowRing three := geo exponents

theorem exponents_index (k : Fin 2) : index three (exponents k) = (![2, 15] : Fin 2 → ℕ) k := by
  fin_cases k <;> simp [exponents, indexAdd, index_single]

theorem exponents_ne (k : Fin 2) : exponents k ≠ 0 := by
  intro h
  have h1 := exponents_index k
  have h0 : index three (0 : three →₀ ℕ) = 1 := by simp [index]
  rw [h, h0] at h1
  fin_cases k <;> simp at h1

theorem operator_eq : operator = Cons.stepsOp exponents fun _ => 1 := by
  have e : (X p3 * X p5 : MvPolynomial three K) = monomial (exponents 1) 1 := by
    change monomial (Finsupp.single p3 1) (1 : K) * monomial (Finsupp.single p5 1) 1 = _
    rw [monomial_mul_monomial, one_mul]
    rfl
  rw [Cons.stepsOp, Fin.sum_univ_two, operator, e, MvPolynomial.C_1, one_mul, one_mul, sub_sub]
  rfl

theorem operator_constant : constantCoeff operator = 1 := by
  rw [operator_eq]
  exact Cons.constantCoeff_stepsOp exponents_ne _

theorem operator_ne_zero : operator ≠ 0 := fun h => by
  have e := operator_constant
  rw [h, map_zero] at e
  exact zero_ne_one e

/-- `(1 - X_2 - X_3X_5) · 1/(1 - X_2 - X_3X_5) = 1`. -/
theorem operator_mul_entry : (operator : RowRing three) * entry = 1 := by
  rw [operator_eq, Cons.coe_stepsOp, mul_comm]
  simpa [entry] using geo_mul exponents_ne

theorem apply_operator (F : Series) : applyOp three operator F = F - V 2 F - V 15 F := by
  rw [operator_eq, Cons.applyOp_stepsOp, Fin.sum_univ_two, exponents_index, exponents_index, one_smul, one_smul, ← sub_sub]
  rfl

theorem seed_eq : PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹ = basisSeed (some Cons.labelOne) := by
  rw [Cons.basisSeed_one]
  exact CandidateI.Opening.unitSeries_eq.symm

variable {F : Series}

theorem equation (hF : IsF215 F) : applyOp three operator F = basisSeed (some Cons.labelOne) := by
  rw [apply_operator, hF.2, seed_eq]

/-- `F_{2,15}` exists and is unique. Uses: none. -/
theorem exists_unique : ∃! F : Series, IsF215 F := by
  refine ⟨operateRow three_prime entry (basisSeed (some Cons.labelOne)), ⟨operateRow_zeroCoeff _ _ _, ?_⟩, fun G hG => ?_⟩
  · rw [← apply_operator, operateRow_polynomial_mul, operator_mul_entry, ← MvPolynomial.coe_one,
      operateRow_polynomial three_prime 1 (basisZero _), opOne, seed_eq]
  · exact (operateRow_from_inverse three_prime operator _ (by rw [mul_comm]; exact operator_mul_entry) hG.1 (equation hG)).symm

/-- **Section 8, "Two bases involving three primes"**: "The only nonzero entry is `1/(1 - X_2 - X_3X_5)` on `Θ_{0,1}`." Uses: none. -/
theorem symbol (hF : IsF215 F) : F = action three_prime (single entry ()) := by
  refine action_geo three_prime (some Cons.labelOne) exponents_ne hF.1 ?_
  rw [Fin.sum_univ_two, exponents_index, exponents_index, ← seed_eq, ← hF.2]
  change F = F - V 2 F - V 15 F + (V 2 F + V 15 F)
  ring

/-! ### The support -/

/-- The exponent vector of `2^m 15^n`. -/
def vector (m n : ℕ) : three →₀ ℕ := ∑ k, (![m, n] : Fin 2 → ℕ) k • exponents k

theorem vector_index (m n : ℕ) : index three (vector m n) = 2 ^ m * 15 ^ n := by
  rw [vector, Cons.index_sum_smul, Fin.prod_univ_two, exponents_index, exponents_index]
  rfl

theorem vector_apply (m n : ℕ) (ℓ : three) : vector m n ℓ = if ℓ = p2 then m else n := by
  rcases three_cases ℓ with rfl | rfl | rfl <;> simp [vector, exponents, Fin.sum_univ_two]

theorem independent_exponents : Function.Injective fun n : Fin 2 → ℕ => ∑ k, n k • exponents k := by
  have two (n : Fin 2 → ℕ) : ∑ k, n k • exponents k = vector (n 0) (n 1) := by
    rw [vector, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  intro n n' h
  have h' : vector (n 0) (n 1) = vector (n' 0) (n' 1) := by
    rw [← two, ← two]
    exact h
  have a := DFunLike.congr_fun h' p2
  have b := DFunLike.congr_fun h' p3
  rw [vector_apply, vector_apply] at a b
  funext k
  fin_cases k
  · simpa using a
  · simpa using b

/-- **Section 8, "Two bases involving three primes"**: "The supported dilations are all `2^i 15^j`, with coefficients `binom(i+j, i)`." The
exponent vector of the dilation determines it, so the second clause names the coefficient at `2^i 15^j`. Uses: none. -/
theorem support :
    listSupport (single entry) = {s | ∃ i j : ℕ, s = 2 ^ i * 15 ^ j} ∧
    ∀ (i j : ℕ) (a : three →₀ ℕ), index three a = 2 ^ i * 15 ^ j → MvPowerSeries.coeff a entry = ((i + j).choose i : K) := by
  constructor
  · refine (geo_list three_prime (some Cons.labelOne) exponents_ne).trans ?_
    ext s
    simp only [exponents_index, Fin.prod_univ_two, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n 0, n 1, rfl⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨![i, j], rfl⟩
  · intro i j a ha
    rw [← vector_index] at ha
    rw [indexInj three_prime ha, vector, entry, CandidateI.Trace.ThreeBases.geo_multinomial three_prime exponents_ne independent_exponents,
      Nat.multinomial_univ_two, ← Nat.add_choose, Nat.choose_symm_add]

/-! ### Divisibility of the operators -/

theorem one_label {T : Alphabet} (Q : MvPolynomial T K) :
    expression T {some Cons.labelOne} (fun _ => Q) = applyOp T Q (basisSeed (some Cons.labelOne)) := by
  rw [expression, Finset.sum_coe_sort ({some Cons.labelOne} : Labels) (fun j => applyOp T Q (basisSeed j)), Finset.sum_singleton]

theorem divides_of_subset (hF : IsF215 F) {T : Alphabet} (hT : PrimeSet T) (h : three ⊆ T) {Q : MvPolynomial T K}
    (rat : applyOp T Q F ∈ rational) : widen h operator ∣ Q := by
  have eq : applyOp T (widen h operator) (applyOp T Q F) = expression T {some Cons.labelOne} fun _ => Q := by
    rw [← opMul hT _ _ hF.1, mul_comm, opMul hT _ _ hF.1, widenAction three_prime hT h _ hF.1, equation hF, one_label]
  exact (scalarRational hT (widenNe h operator_ne_zero) (opNormalized Q hF.1) eq).mp rat ⟨_, Finset.mem_singleton_self _⟩

theorem operator_coeff (x : three →₀ ℕ) :
    operator.coeff x = (if 0 = x then 1 else 0) - ((if exponents 0 = x then 1 else 0) + if exponents 1 = x then 1 else 0) := by
  rw [operator_eq, Cons.stepsOp, MvPolynomial.coeff_sub, MvPolynomial.coeff_one, Fin.sum_univ_two, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, one_mul, one_mul]

theorem exponents_ne_exponents : exponents 0 ≠ exponents 1 := fun h => by
  have e := congrArg (index three) h
  rw [exponents_index, exponents_index] at e
  simp at e

theorem exponents_mem (k : Fin 2) : exponents k ∈ operator.support := by
  rw [MvPolynomial.mem_support_iff, operator_coeff]
  have h := exponents_ne_exponents
  have h0 := exponents_ne 0
  have h1 := exponents_ne 1
  fin_cases k
  · simp [h0.symm, h.symm]
  · simp [h1.symm, h]

theorem support_cases {x : three →₀ ℕ} (hx : x ∈ operator.support) : x = 0 ∨ ∃ k, x = exponents k := by
  rw [MvPolynomial.mem_support_iff, operator_coeff] at hx
  by_contra h
  push Not at h
  exact hx (by simp [h.1.symm, (h.2 0).symm, (h.2 1).symm])

theorem mem_vars_of_degree {T : Alphabet} {Q : MvPolynomial T K} {p : T} (h : 0 < degreeOf p Q) : p ∈ Q.vars := by
  rw [degreeOf_def, Multiset.count_pos] at h
  rw [vars_def, Multiset.mem_toFinset]
  exact h

/-- A nonzero multiple of `1 - X_2 - X_3X_5` contains the variables `X_2`, `X_3` and `X_5`. -/
theorem involves {T : Alphabet} (h : three ⊆ T) {Q : MvPolynomial T K} (nz : Q ≠ 0) (dvd : widen h operator ∣ Q) (ℓ : three) :
    includePrime h ℓ ∈ Q.vars := by
  have degree : 0 < degreeOf ℓ operator := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < exponents k ℓ := by
      rcases three_cases ℓ with rfl | rfl | rfl
      · exact ⟨0, by simp [exponents]⟩
      · exact ⟨1, by simp [exponents]⟩
      · exact ⟨1, by simp [exponents]⟩
    rw [degreeOf_eq_sup]
    exact hk.trans_le (Finset.le_sup (f := fun m : three →₀ ℕ => m ℓ) (exponents_mem k))
  have inj : Function.Injective (includePrime h) := fun _ _ e => Subtype.ext (congrArg (fun p : T => p.val) e)
  obtain ⟨N, rfl⟩ := dvd
  refine mem_vars_of_degree ?_
  rw [degreeOf_mul_eq (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz), widen, degreeOf_rename_of_injective inj]
  exact Nat.add_pos_left degree _

/-- **Section 8, "Two bases involving three primes"**: "Any nonzero operator taking `F_{2,15}` to a rational function is divisible by
`1 - X_2 - X_3X_5`, so involves all three primes." Here `Q` is a polynomial over any finite set `T` of primes; the first conclusion is `{2, 3, 5} ⊆ T`.
Uses: none. Difference: none. -/
theorem divides (hF : IsF215 F) {T : Alphabet} (hT : PrimeSet T) {Q : MvPolynomial T K} (nz : Q ≠ 0) (rat : applyOp T Q F ∈ rational) :
    ∃ h : three ⊆ T, widen h operator ∣ Q ∧ ∀ ℓ : three, includePrime h ℓ ∈ Q.vars := by
  have left : three ⊆ three ∪ T := Finset.subset_union_left
  have right : T ⊆ three ∪ T := Finset.subset_union_right
  have hU := primeUnion three_prime hT
  have big : widen left operator ∣ widen right Q := divides_of_subset hF hU left (by rw [widenAction hT hU right _ hF.1]; exact rat)
  have h : three ⊆ T := by
    intro p hp
    obtain ⟨q, -, e⟩ := mem_vars_rename (includePrime right) Q (involves left (widenNe right nz) big ⟨p, hp⟩)
    have val : q.val = p := congrArg Subtype.val e
    exact val ▸ q.property
  have dvd := divides_of_subset hF hT h rat
  exact ⟨h, dvd, involves h nz dvd⟩

/-- **Section 8, "Two bases involving three primes"**: "Its product with the entry on `Θ_{0,1}` is nonzero, which also rules out a polynomial right-hand
side": no equation `Q(V) F_{2,15} = R` with `Q ≠ 0`, over any finite set of primes, has a polynomial `R`. Uses: none. Difference: none. -/
theorem not_polynomial (hF : IsF215 F) (T : Alphabet) : ¬ PolynomialSolution T F := by
  rintro ⟨hT, -, Q, nz, R, eq⟩
  obtain ⟨h, ⟨N, hN⟩, -⟩ := divides hF hT nz (by rw [eq]; exact polyRational R)
  have N0 : N ≠ 0 := by
    rintro rfl
    exact nz (by rw [hN, mul_zero])
  have seed : applyOp T N (basisSeed (some Cons.labelOne)) = R := by
    rw [← eq, hN, mul_comm, opMul hT _ _ hF.1, widenAction three_prime hT h _ hF.1, equation hF]
  have hE : PrimeSet (extra R) := by
    intro p hp
    obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp hd).1
  have hU := primeUnion hT hE
  have sub : T ⊆ T ∪ extra R := Finset.subset_union_left
  have zero : PowerSeries.constantCoeff (R : Series) = 0 := by
    rw [← eq]
    exact opNormalized Q hF.1
  obtain ⟨A, hA⟩ := encode hU R zero Finset.subset_union_right
  have ne : (none : Option Label) ≠ some Cons.labelOne := (Option.some_ne_none _).symm
  have value (C : Option Label → MvPolynomial (T ∪ extra R : Alphabet) K) :
      expression (T ∪ extra R) {none, some Cons.labelOne} (fun j => C j.val) =
        applyOp _ (C none) PowerSeries.X + applyOp _ (C (some Cons.labelOne)) (basisSeed (some Cons.labelOne)) := by
    rw [expression, Finset.sum_coe_sort ({none, some Cons.labelOne} : Labels) (fun j => applyOp _ (C j) (basisSeed j)), Finset.sum_pair ne,
      show basisSeed none = (PowerSeries.X : Series) from impulseSeed]
  have same := (value fun j => if j = none then A else 0).trans <| Eq.trans ?_ (value fun j => if j = none then 0 else widen sub N).symm
  · have at_seed := congrFun (expressionInjective hU same) ⟨some Cons.labelOne, by simp⟩
    simp only [reduceCtorEq, ite_false] at at_seed
    exact widenNe sub N0 at_seed.symm
  · simp only [reduceCtorEq, ite_true, ite_false]
    rw [hA, opZero, opZero, add_zero, zero_add, widenAction hT hU sub _ (basisZero _), seed]

/-! ### The limiting support -/

/-- The point `x_2 = t`, `(x_3, x_5) = (1 - t)(log 3, log 5)/log 15` of the simplex. -/
def point (t : ℝ) : three → ℝ := fun ℓ => if ℓ = p2 then t else (1 - t) * (Real.log (ℓ : ℕ) / Real.log 15)

theorem point_two (t : ℝ) : point t p2 = t := ite_eq_left rfl

theorem point_three (t : ℝ) : point t p3 = (1 - t) * (Real.log 3 / Real.log 15) := by
  rw [point, ite_eq_right (by simp)]
  norm_num

theorem point_five (t : ℝ) : point t p5 = (1 - t) * (Real.log 5 / Real.log 15) := by
  rw [point, ite_eq_right (by simp)]
  norm_num

theorem shares : Real.log 3 / Real.log 15 + Real.log 5 / Real.log 15 = 1 := by
  have pos : Real.log 15 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [← add_div, ← Real.log_mul (by norm_num) (by norm_num), show (3 : ℝ) * 5 = 15 by norm_num, div_self pos]

theorem share_two : Fam.xvec three 2 = point 1 := by
  refine (xvec_prime three_prime p2).trans ?_
  funext ℓ
  by_cases h : ℓ = p2
  · subst h
    rw [Pi.single_eq_same, point_two]
  · rw [Pi.single_eq_of_ne h, point, ite_eq_right h, sub_self, zero_mul]

theorem share_fifteen : Fam.xvec three 15 = point 0 := by
  have fac (ℓ : three) : (15 : ℕ).factorization (ℓ : ℕ) = vector 0 1 ℓ := by
    rw [← CandidateI.Trace.ThreeBases.index_fac three_prime, vector_index]
    norm_num
  funext ℓ
  rw [Fam.xvec, fac, vector_apply, point]
  split_ifs
  · simp
  · rw [Nat.cast_one, one_mul, sub_zero, one_mul]
    norm_num

theorem limiting_segment : limitingSupport (single entry) = segment ℝ (point 0) (point 1) := by
  rw [limitingSupport_eq, support.1, limSupport_two three_prime (b := 2) (b' := 15) (by norm_num) (by norm_num), share_two, share_fifteen,
    segment_symm]

/-- **Section 8, "Two bases involving three primes"**: "For `S = {2, 3, 5}` their limiting prime shares fill the segment `x_2 = t`,
`(x_3, x_5) = (1 - t)(log 3, log 5)/log 15`, `0 ≤ t ≤ 1`." Uses: none. Difference: none. -/
theorem limiting_support :
    limitingSupport (single entry) = {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x p2 = t ∧
      x p3 = (1 - t) * (Real.log 3 / Real.log 15) ∧ x p5 = (1 - t) * (Real.log 5 / Real.log 15)} := by
  rw [limiting_segment, segment_eq_image]
  have combination (t : ℝ) : (1 - t) • point 0 + t • point 1 = point t := by
    funext ℓ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, point]
    split_ifs <;> ring
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht.1, ht.2, (congrFun (combination t) p2).trans (point_two t), (congrFun (combination t) p3).trans (point_three t),
      (congrFun (combination t) p5).trans (point_five t)⟩
  · rintro ⟨t, h0, h1, h2, h3, h5⟩
    refine ⟨t, ⟨h0, h1⟩, ?_⟩
    change (1 - t) • point 0 + t • point 1 = x
    rw [combination]
    funext ℓ
    rcases three_cases ℓ with rfl | rfl | rfl
    · rw [point_two, h2]
    · rw [point_three, h3]
    · rw [point_five, h5]

/-- **Section 8, "Two bases involving three primes"**: "Each region `x ≥ b` of Theorem 6.3 requires `t ∈ [b_2, 1 - b_3 - b_5]`, so the admissible
`t` form an interval of length at most `1 - ‖b‖₁`." The set is an interval because it is convex; `∑ b` is `‖b‖₁` for `b ≥ 0`. Uses: none. -/
theorem region (b : three → ℝ) :
    let A : Set ℝ := {t | ∀ ℓ, b ℓ ≤ point t ℓ}
    Convex ℝ A ∧ A ⊆ Set.Icc (b p2) (1 - b p3 - b p5) ∧ (1 - b p3 - b p5) - b p2 = 1 - ∑ ℓ, b ℓ := by
  refine ⟨?_, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · intro t ht u hu r s hr hs sum ℓ
    have e : point (r • t + s • u) ℓ = r * point t ℓ + s * point u ℓ := by
      simp only [point, smul_eq_mul]
      split_ifs
      · rfl
      · linear_combination (-(Real.log (ℓ : ℕ) / Real.log 15)) * sum
    rw [e]
    calc b ℓ = r * b ℓ + s * b ℓ := by rw [← add_mul, sum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ht ℓ) hr) (mul_le_mul_of_nonneg_left (hu ℓ) hs)
  · exact (ht p2).trans_eq (point_two t)
  · have h3 := (ht p3).trans_eq (point_three t)
    have h5 := (ht p5).trans_eq (point_five t)
    have sum : (1 - t) * (Real.log 3 / Real.log 15) + (1 - t) * (Real.log 5 / Real.log 15) = 1 - t := by rw [← mul_add, shares, mul_one]
    linarith
  · rw [CandidateI.Trace.Cover.sum_three]
    ring

/-- **Section 8, "Two bases involving three primes"**: "Thus covering the segment costs at least one." So no finite family of regions satisfies the
hypothesis of Theorem 6.3. Uses: none. Difference: none. -/
theorem no_strict_cover {ι : Type} [Fintype ι] (b : ι → three → ℝ) (pos : ∀ i ℓ, 0 ≤ b i ℓ) (le : ∀ i, ∑ ℓ, b i ℓ ≤ 1)
    (cover : ∀ x ∈ limitingSupport (single entry), ∃ i, ∀ ℓ, b i ℓ ≤ x ℓ) : 1 ≤ ∑ i, (1 - ∑ ℓ, b i ℓ) := by
  have zero : point 0 ∈ limitingSupport (single entry) := by
    rw [limiting_segment]
    exact left_mem_segment ℝ _ _
  have one : point 1 ∈ limitingSupport (single entry) := by
    rw [limiting_segment]
    exact right_mem_segment ℝ _ _
  refine CandidateI.Trace.NoCover.no_cover ?_ ⟨_, zero⟩ (fun x hx => ?_) (fun ℓ => ?_) b pos le cover
  · rw [limiting_segment]
    exact (convex_segment _ _).isPreconnected
  · rw [limitingSupport_eq] at hx
    exact (Fam.limSupport_sub three three_prime (listSupport_smooth three_prime _) hx).2
  · rcases three_cases ℓ with rfl | rfl | rfl
    · exact ⟨_, zero, point_two 0⟩
    · exact ⟨_, one, by rw [point_three, sub_self, zero_mul]⟩
    · exact ⟨_, one, by rw [point_five, sub_self, zero_mul]⟩

/-- **Section 8, "Two bases involving three primes"**: "Thus Theorem 2.8 also fails to apply." Its condition on the support fails for every two primes `P`
(the distinguished one) and `Q` of `{2, 3, 5}`, all constants `c > 0`, `Γ ≥ 1` and every finite family of bases. Uses: none. Difference: none. -/
theorem no_face {P Q : three} (PQ : P ≠ Q) {c Γ : ℝ} (hc : 0 < c) (hΓ : 1 ≤ Γ) {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i) :
    ¬ ∀ s ∈ listSupport (single entry),
      (s : ℝ) / (((P : ℕ) : ℝ) ^ s.factorization P * ((Q : ℕ) : ℝ) ^ s.factorization Q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization P : ℝ) * Real.log ((P : ℕ) : ℝ) ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j := by
  have mem (m n : ℕ) : index three (vector m n) ∈ listSupport (single entry) := by
    rw [support.1, vector_index]
    exact ⟨m, n, rfl⟩
  have square (k : ℕ) : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  obtain ⟨R, PR, QR⟩ : ∃ R : three, P ≠ R ∧ Q ≠ R := by
    rcases three_cases P with rfl | rfl | rfl <;> rcases three_cases Q with rfl | rfl | rfl
    · exact absurd rfl PQ
    · exact ⟨p5, by simp, by simp⟩
    · exact ⟨p3, by simp, by simp⟩
    · exact ⟨p5, by simp, by simp⟩
    · exact absurd rfl PQ
    · exact ⟨p2, by simp, by simp⟩
    · exact ⟨p3, by simp, by simp⟩
    · exact ⟨p2, by simp, by simp⟩
    · exact absurd rfl PQ
  by_cases h : P = p2
  · -- the dilations `2^k 15^(k²)`
    subst h
    exact CandidateI.Printed.not_face three_prime (φ := p3) PQ PR QR _ (fun k => vector k (k ^ 2)) (fun k => by rw [vector_apply, ite_eq_left rfl])
      (fun k => by rw [vector_apply, ite_eq_right (by simp)]) (fun k => by rw [vector_apply, ite_eq_right PR.symm]; exact square k)
      (fun k => mem _ _) hc hΓ b hb
  · -- the dilations `2^(k²) 15^k`
    refine CandidateI.Printed.not_face three_prime (φ := p2) PQ PR QR _ (fun k => vector (k ^ 2) k) (fun k => by rw [vector_apply, ite_eq_right h])
      (fun k => by rw [vector_apply, ite_eq_left rfl]) (fun k => ?_) (fun k => mem _ _) hc hΓ b hb
    rw [vector_apply]
    split_ifs
    · exact square k
    · exact le_rfl

/-! ### Values and derivatives -/

/-- The exponent vectors of `1 - X_2 - X_3X_5` span a plane at most. -/
theorem plane : BetaI.Bridge.dim operator.support ≤ 2 := by
  let v : Fin 2 → three → ℚ := fun k => BetaI.Bridge.vec (exponents k)
  have sub : Submodule.span ℚ (BetaI.Bridge.vec '' (operator.support : Set (three →₀ ℕ))) ≤ Submodule.span ℚ (Set.range v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases support_cases hx with rfl | ⟨k, rfl⟩
    · have z : BetaI.Bridge.vec (0 : three →₀ ℕ) = 0 := by
        funext ℓ
        simp [BetaI.Bridge.vec]
      rw [z]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨k, rfl⟩
  have card : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) ≤ 2 :=
    (finrank_range_le_card (R := ℚ) v).trans_eq (Fintype.card_fin 2)
  exact (Submodule.finrank_mono sub).trans card

variable {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K}

/-- **Section 16, the example after Corollary 16.2**, for the first `N` powers of `α` and the derivatives through order `J`: at every place `v` of every
number field and every nonzero algebraic `α` with `|α|_v < 1`, the series of the values `(θ^j F)(α^n)` and `F^{(j)}(α^n)` converge absolutely; for the
Euler derivatives, and for the ordinary ones, the values with `1 ≤ n ≤ N`, `j ≤ J` have transcendence degree `(J + 1)(N - ⌊N/15⌋)`, and those
with `15 ∤ n` form a transcendence basis. Uses: none. Difference: none. -/
theorem values (hF : IsF215 F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) (N J : ℕ) : PrintedJets φ α F 15 N J := by
  have largest : ∀ x ∈ operator.support, index three x ≤ index three (exponents 1) := by
    intro x hx
    rw [exponents_index]
    rcases support_cases hx with rfl | ⟨k, rfl⟩
    · simp [index]
    · rw [exponents_index]
      fin_cases k <;> simp
  have h := CandidateI.Printed.FirstPowers.jets_two three_prime Cons.labelOne entry operator 1
    (by rw [operator_mul_entry, MvPolynomial.coe_one]) isRelPrime_one_right operator_constant (exponents 1) (exponents_mem 1) largest J N v φ plane
    nz lt
  have e : CandidateI.Printed.FirstPowers.single three_prime Cons.labelOne entry = F := (symbol hF).symm
  rw [e, exponents_index] at h
  exact h

/-- **Section 16, the example after Corollary 16.2**: "Thus at every contracting place of every nonzero algebraic `α` the first hundred values
`F_{2,15}(α^n)` have transcendence degree `94`, and with the derivatives through order `J` the degree is `94(J + 1)`." Uses: none.
Difference: the derivatives are the Euler ones in the second clause and the ordinary ones in the third; the convergence is in `values`. `degreeAt φ y`
is the transcendence degree of `K(y)` over `K`, where `K` acts through `φ`. -/
theorem hundred_values (hF : IsF215 F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) (J : ℕ) :
    BetaI.PowerBasis.degreeAt φ (fun n : ↥(Icc 1 100) => powVal φ α F n) = 94 ∧
    BetaI.PowerBasis.degreeAt φ (fun t : ↥(Icc 1 100) × Fin (J + 1) => powVal φ α (euler t.2 F) t.1) = ((94 * (J + 1) : ℕ) : Cardinal) ∧
    BetaI.PowerBasis.degreeAt φ (fun t : ↥(Icc 1 100) × Fin (J + 1) => powVal φ α (ordinary t.2 F) t.1) = ((94 * (J + 1) : ℕ) : Cardinal) := by
  have count (J : ℕ) : (J + 1) * (100 - 100 / 15) = 94 * (J + 1) := by rw [mul_comm]
  have h := (values v φ hF nz lt 100 J).2
  have h0 : BetaI.PowerBasis.degreeAt φ (fun t : ↥(Icc 1 100) × Fin (0 + 1) => powVal φ α (euler t.2 F) t.1) = (((0 + 1) * (100 - 100 / 15) : ℕ) : Cardinal) :=
    (values v φ hF nz lt 100 0).2.1.1
  refine ⟨?_, by rw [← count]; exact h.1.1, by rw [← count]; exact h.2.1⟩
  have same : (Set.range fun t : ↥(Icc 1 100) × Fin (0 + 1) => powVal φ α (euler t.2 F) t.1) =
      Set.range fun n : ↥(Icc 1 100) => powVal φ α F n := by
    ext y
    constructor
    · rintro ⟨⟨n, j, hj⟩, rfl⟩
      obtain rfl : j = 0 := by omega
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(n, 0), rfl⟩
  rw [BetaI.PowerBasis.degreeAt, same] at h0
  rw [BetaI.PowerBasis.degreeAt, h0]
  norm_num

/-- If the entries `y n j`, `1 ≤ n ≤ N`, `D ∤ n`, `j ≤ J`, are algebraically independent for all `N` and `J`, the whole family is. -/
theorem whole_family {A B : Type} [Field A] [Field B] [Algebra A B] {D : ℕ} {y : ℕ → ℕ → B} (h : ∀ N J, JetConclusion A D N J y) :
    AlgebraicIndependent A fun t : {n : ℕ // 0 < n ∧ ¬ D ∣ n} × ℕ => y t.1.val t.2 := by
  refine algebraicIndependent_of_finite_type fun s fin => ?_
  obtain ⟨N, hN⟩ := (fin.image fun t => t.1.val).bddAbove
  obtain ⟨J, hJ⟩ := (fin.image fun t => t.2).bddAbove
  have mem (t : s) : t.1.1.val ∈ BetaI.FirstPowers.kept N D := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨t.1.1.2.1, hN ⟨t.1, t.2, rfl⟩⟩, fun m => ?_⟩
    obtain ⟨k, -, e⟩ := Finset.mem_image.mp m
    exact t.1.1.2.2 ⟨k, e.symm⟩
  have bound (t : s) : t.1.2 < J + 1 := Nat.lt_succ_of_le (hJ ⟨t.1, t.2, rfl⟩)
  have base := ((h N J).2.1).map' (f := IntermediateField.val _) Subtype.val_injective
  refine base.comp (fun t : s => ((⟨t.1.1.val, mem t⟩, ⟨t.1.2, bound t⟩) : ↥(BetaI.FirstPowers.kept N D) × Fin (J + 1))) fun t u e => ?_
  have e1 : t.1.1.val = u.1.1.val := congrArg (fun p => p.1.val) e
  have e2 : t.1.2 = u.1.2 := congrArg (fun p => p.2.val) e
  exact Subtype.ext (Prod.ext (Subtype.ext e1) e2)

/-- **Section 16, the example after Corollary 16.2**: "the values and all derivatives at the powers `α^n` with `15 ∤ n` are jointly algebraically
independent." First clause: Euler derivatives `θ^j F`; second clause: ordinary derivatives `F^{(j)}`; `j = 0` gives the values. Uses: none. -/
theorem jointly_independent (hF : IsF215 F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    (AlgebraicIndependent K fun t : {n : ℕ // 0 < n ∧ ¬ 15 ∣ n} × ℕ => powVal φ α (euler t.2 F) t.1.val) ∧
      AlgebraicIndependent K fun t : {n : ℕ // 0 < n ∧ ¬ 15 ∣ n} × ℕ => powVal φ α (ordinary t.2 F) t.1.val := by
  let _ := φ.toAlgebra
  exact ⟨whole_family (y := fun n j => powVal φ α (euler j F) n) fun N J => (values v φ hF nz lt N J).2.1,
    whole_family (y := fun n j => powVal φ α (ordinary j F) n) fun N J => (values v φ hF nz lt N J).2.2⟩

/-- **Section 8, "Two bases involving three primes"**: "Hence `F_{2,15}(2/3)` is transcendental at the real and, separately, at the `2`-adic place."
`v` is a place of `ℚ`, real or `2`-adic, and `φ` an embedding of the algebraic numbers in the field of values at `v`; the series converges absolutely.
Uses: none. Difference: none. -/
theorem transcendental_two_thirds (hF : IsF215 F) (v : I4Descenso.Place ℚ) (φ : K →+* I4Descenso.evaluationField v)
    (hv : (∃ w : InfinitePlace ℚ, v = .inl w) ∨ ∃ w : FinitePlace ℚ, v = .inr w ∧ w 2 < 1) :
    letI := φ.toAlgebra
    Absolute φ (φ (2 / 3)) F (∑' n, φ (PowerSeries.coeff n F) * φ (2 / 3) ^ n) ∧
      Transcendental K (∑' n, φ (PowerSeries.coeff n F) * φ (2 / 3) ^ n) := by
  let _ := φ.toAlgebra
  have small : ‖φ (2 / 3)‖ < 1 := by
    have h := CandidateI.Values.norm_image v φ (2 / 3)
    push_cast at h
    exact h.trans_lt ((CandidateI.Values.twoThirds_contracts v).mpr hv)
  have nz : (2 / 3 : K) ≠ 0 := by norm_num
  have e : powVal φ (2 / 3) F 1 = ∑' n, φ (PowerSeries.coeff n F) * φ (2 / 3) ^ n := by
    rw [powVal, pow_one]
    rfl
  constructor
  · have conv := ((values v φ hF nz small 1 0).1 1 (by simp) 0).1
    rw [pow_one] at conv
    rw [← e]
    exact conv
  · have all := (jointly_independent v φ hF nz small).1
    have one := all.comp (fun _ : Unit => ((⟨1, one_pos, by norm_num⟩ : {n : ℕ // 0 < n ∧ ¬ 15 ∣ n}), 0)) fun _ _ _ => rfl
    have t := algebraicIndependent_unique_type_iff.mp one
    rw [← e]
    exact t

/-- **Section 8, "Two bases involving three primes"**: "Here (PS) fails since `(3/2)^e ∉ ℤ` for `e ≥ 1`": the condition of Theorem 2.1 (b) fails at `2/3`
for every exponent. Uses: none. -/
theorem mark_fails {e : ℕ} (he : 1 ≤ e) : ¬ PisotSalem (2 / 3) e := by
  rintro ⟨int, -⟩
  have cast : ((embed (2 / 3))⁻¹ ^ e : ℂ) = algebraMap ℚ ℂ ((3 / 2) ^ e) := by
    rw [map_div₀, map_ofNat, map_ofNat, map_pow, map_div₀, map_ofNat, map_ofNat, inv_div]
  rw [cast, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at int
  obtain ⟨m, hm⟩ := int
  have q : (m : ℚ) * 2 ^ e = 3 ^ e := by
    rw [show (m : ℚ) = (3 / 2) ^ e from hm, div_pow, div_mul_cancel₀ _ (pow_ne_zero e two_ne_zero)]
  have z : m * 2 ^ e = 3 ^ e := by exact_mod_cast q
  have two : (2 : ℤ) ∣ 3 ^ e := z ▸ Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) m
  have := Int.prime_two.dvd_of_dvd_pow two
  omega

end CandidateI.Text.TwoBasesThreePrimes
