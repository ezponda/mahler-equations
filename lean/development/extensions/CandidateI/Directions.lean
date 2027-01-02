import CandidateI.Width
import Bridge
import Symbols
import ArticleOne.I4BaseFaceFunctional

/-!
# Theorem A(1) of Article I: two exponent directions

Printed statement (Article I, Theorem A(1) and the last sentence of Theorem A):
the vectors `a - b`, where `X^a` and `X^b` are monomials of one and the same
operator `Pᵢ`, together span over `ℚ` a space of dimension at most two. Then the
rank and affine-ideal conclusions hold in the given complex embedding and, for
every nonzero algebraic `α`, at every contracting place.

The geometric input of Corollary `twodirections` (a normalized common
denominator whose support spans at most two dimensions) is **derived** here
from the operators, not supplied:

1. `ArticleI.normalizedOperator` (historical, Lemma `seed` and the minimum-weight
   argument) gives a divisor `Qᵢ ∣ Pᵢ` with `Qᵢ(0) ≠ 0` that still clears `fᵢ`;
2. `effectiveDataOf` builds the normal-form data on these `Qᵢ`, over an alphabet
   `T ⊇ S` containing the primes of the seed conductors;
3. `CandidateI.Width.mem_diffSpace_of_dvd` (Lemma `width`, Proposition `diffspan`)
   puts every exponent of every `Qᵢ` in `L = Σᵢ L(Pᵢ)`;
4. `BetaI.Bridge.localOfPlane` (beta, two rays from the plane, the cone, the
   coprime branch and the common-prime branch) gives the conclusion at the place.

The original two-prime theorem `I4Base.A1` is recovered as `twoPrimes`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Finset MvPolynomial
open scoped Classical

namespace CandidateI.A1
noncomputable section

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

theorem vec_eq : (BetaI.Bridge.vec : Expn S → S → ℚ) = Width.vec := rfl

theorem includePrime_injective {T : Alphabet} (sub : S ⊆ T) :
    Function.Injective (includePrime sub) := by
  intro x y e
  have h := congrArg Subtype.val e
  exact Subtype.ext h

/-- Normalization at the origin for a prescribed operator: prefix data whose
denominator divides the given `P` (from `ArticleI.normalizedOperator`). -/
theorem prefixOf (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0) {g : Series}
    (hz : PowerSeries.constantCoeff g = 0) (hr : AllowedRHS (applyOp S P g)) :
    ∃ a : PrefixData S g, a.Q ∣ P := by
  obtain ⟨Q, dvd, u, h⟩ := normalizedOperator hs hp hz hr
  have hu : IsUnit (Q : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq]
    exact isUnit_iff_ne_zero.mpr u
  obtain ⟨U, inv⟩ := hu.exists_right_inv
  exact ⟨⟨Q, u, U, (mul_comm _ _).trans inv, h⟩, dvd⟩

/-- The normal-form data of `I4Base.PrintedFace.effectiveData`, built on
prescribed prefix data, so that the denominators are known: each is the
widening of the given `Q`. -/
theorem effectiveDataOf (hs : PrimeSet S) (pre : ∀ i, PrefixData S (f i))
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0) :
    ∃ (T : Alphabet) (sub : S ⊆ T), PrimeSet T ∧
      ∃ a : ∀ i, Effective.Data T (f i), (∀ i, SolutionOn T (f i)) ∧
        ∀ i, (a i).Q = widen sub (pre i).Q := by
  choose D L primes build using fun i => finiteExpression (rationalSeedSpace (pre i).rhs)
  let T := S ∪ univ.biUnion D
  have sub : S ⊆ T := subset_union_left
  have ht : PrimeSet T := primeUnion hs fun t ht => by
    obtain ⟨i, _, h⟩ := mem_biUnion.mp ht
    exact primes i t h
  choose N eq using fun i => build i T (L i) ht
    ((subset_biUnion_of_mem D (mem_univ i)).trans subset_union_right) Subset.rfl
  have row (i : I) :
      (widen sub (pre i).Q : RowRing T) *
        MvPowerSeries.rename (includePrime sub) (pre i).U = 1 := by
    rw [widen, ← MvPowerSeries.rename_coe, ← map_mul, mul_comm, (pre i).inv, map_one]
  have unit (i : I) : MvPolynomial.constantCoeff (widen sub (pre i).Q) ≠ 0 := by
    simpa only [widen, MvPolynomial.constantCoeff_rename] using (pre i).unit
  have eqT (i : I) : applyOp T (widen sub (pre i).Q) (f i) = expression T (L i) (N i) :=
    (widenAction hs ht sub _ (hz i)).trans (eq i)
  let a (i : I) : Effective.Data T (f i) :=
    ⟨L i, widen sub (pre i).Q, unit i, N i, eqT i,
      fun j => (N i j : RowRing T) * MvPowerSeries.rename (includePrime sub) (pre i).U,
      fun j => by rw [mul_left_comm, row i, mul_one]⟩
  refine ⟨T, sub, ht, a, ?_, fun _ => rfl⟩
  intro i
  exact ⟨ht, hz i, _, fun h => unit i (by rw [h]; simp),
    (eqT i).symm ▸ expressionAllowed ht (N i)⟩

/-- Exponent vectors of divisors of `∏ᵢ Pᵢ` with nonzero constant term, read
after widening to an alphabet `T ⊇ S`, span at most `dim L` dimensions. -/
theorem dim_le_of_dvd (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    {T : Alphabet} (sub : S ⊆ T) {J : Type} [Fintype J] (Q : J → MvPolynomial T K)
    (dvd : ∀ j, Q j ∣ ∏ i, widen sub (P i))
    (h0 : ∀ j, MvPolynomial.constantCoeff (Q j) ≠ 0) :
    BetaI.Bridge.dim (univ.biUnion fun j => (Q j).support) ≤
      Module.finrank ℚ (Width.diffSpace P) := by
  let PT : I → MvPolynomial T K := fun i => rename (includePrime sub) (P i)
  have hPT (i : I) : PT i ≠ 0 := fun h =>
    hP i (rename_injective _ (includePrime_injective sub) (by rw [map_zero]; exact h))
  have span := Width.span_le_diffSpace PT hPT Q dvd h0
  have sub' : BetaI.Bridge.vec '' ((univ.biUnion fun j => (Q j).support : Finset (Expn T)) :
      Set (Expn T)) ⊆ ⋃ j, Width.vec '' ((Q j).support : Set (Expn T)) := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨j, _, hb⟩ := mem_biUnion.mp (Finset.mem_coe.mp hb)
    exact Set.mem_iUnion.mpr ⟨j, b, hb, rfl⟩
  calc BetaI.Bridge.dim (univ.biUnion fun j => (Q j).support)
      ≤ Module.finrank ℚ (Width.diffSpace PT) :=
        Submodule.finrank_mono ((Submodule.span_mono sub').trans span)
    _ ≤ Module.finrank ℚ (Width.diffSpace P) :=
        Width.finrank_diffSpace_rename (includePrime_injective sub) P

/-- The support bound of Corollary `twodirections` for the denominators of the
data, derived from the exponent differences of the operators. -/
theorem dim_le (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    {T : Alphabet} (sub : S ⊆ T) {g : I → Series} (a : ∀ i, Effective.Data T (g i))
    (dvd : ∀ i, (a i).Q ∣ widen sub (P i)) :
    BetaI.Bridge.dim (univ.biUnion fun i => (a i).Q.support) ≤
      Module.finrank ℚ (Width.diffSpace P) :=
  dim_le_of_dvd P hP sub (fun i => (a i).Q)
    (fun i => (dvd i).trans (Finset.dvd_prod_of_mem (fun i => widen sub (P i)) (mem_univ i)))
    (fun i => (a i).unit)

/-- **Theorem A(1) of Article I at a prescribed contracting place.** Let `fᵢ` be
normalized solutions of `Pᵢ(V) fᵢ = Rᵢ` over one alphabet of primes, with no
condition on the operators (`Pᵢ(0) = 0`, common factors and monomial factors are
allowed) other than that the exponent differences of the `Pᵢ` span at most two
dimensions. Then at every contracting place `v` and every embedding `φ` of `K`
into the evaluation field of `v` with `0 < ‖φ α‖ < 1`: rank and affine ideal of
the values agree with those of the functions, with the lower bound of
Theorem 8.1 (face form); and the functional degree equals the rank. -/
theorem atPlace {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (Width.diffSpace P) ≤ 2)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FaceLocalBound φ f α ∧ R1.functionalDegree f = ↑(classRank f) := by
  choose pre dvd using fun i => prefixOf hs (hP i) (hz i) (hr i)
  obtain ⟨T, sub, ht, a, sol, hQ⟩ := effectiveDataOf hs pre hz
  have dvdT (i : I) : (a i).Q ∣ widen sub (P i) := by
    rw [hQ i]
    exact map_dvd _ (dvd i)
  exact ⟨BetaI.Bridge.localOfPlane ht sol v φ nz lt a
      ((dim_le P hP sub a dvdT).trans hd),
    I4Base.PrintedFace.functionalDegree hs fun i => ⟨hs, hz i, P i, hP i, hr i⟩⟩

/-- Complex counterpart of `BetaI.TwoBases.coneLocalAtPlace` (same two branches:
coprime bases through `BetaI.TwoBases.specializes`, a common prime through the
face theorem `StableI.Face.specializes`). -/
theorem coneComplex (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α)
    {p q C : ℕ} (hp : 1 < p) (hq : 1 < q) (hC : 0 < C)
    (a : ∀ i, Effective.Data S (f i)) (h : BetaI.TwoBases.Cone p q C (Effective.support a)) :
    Specializes f α := by
  by_cases cop : p.Coprime q
  · exact BetaI.TwoBases.specializes hs sol hx hp hq cop a
      (BetaI.TwoBases.supportOfCone hp hq hC h)
  obtain ⟨l, hl, d⟩ := Nat.exists_prime_and_dvd (show p.gcd q ≠ 1 from cop)
  obtain ⟨r, hr, pr⟩ := Nat.exists_infinite_primes (l + 1)
  have pp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have pq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have pl : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  let c := Real.log l / (Real.log p + Real.log q)
  have pc : 0 < c := by unfold c; positivity
  let b := Real.log ((C * p * q : ℕ) : ℝ)
  refine StableI.Face.specializes hs sol hx
    (show Empty → Expn S from fun i => nomatch i) (by intro i; cases i)
    (U := 0) (loss := c * b) hl pr (by omega) pc a ?_
  intro t ht
  by_cases z : t = 0
  · left
    rw [z, Nat.cast_zero]
    positivity
  right
  left
  exact BetaI.TwoBases.frequentPrime hp hq hl (d.trans (Nat.gcd_dvd_left p q))
    (d.trans (Nat.gcd_dvd_right p q)) (BetaI.TwoBases.supportOfCone hp hq hC h) ht
    (Nat.pos_of_ne_zero z)

/-- Complex counterpart of `BetaI.Bridge.localOfPlane`. -/
theorem localComplex (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α)
    (a : ∀ i, Effective.Data S (f i))
    (hd : BetaI.Bridge.dim (univ.biUnion fun i => (a i).Q.support) ≤ 2) :
    Specializes f α := by
  obtain ⟨p, q, hp, hq, h⟩ := BetaI.Bridge.twoRays hs _ hd
  obtain ⟨C, hC, hcone⟩ := BetaI.Denominator.supportOfDenominator a
    (fun i b hb => h b (mem_biUnion.mpr ⟨i, mem_univ i, hb⟩))
  exact coneComplex hs sol hx hp hq hC a hcone

/-- **Theorem A(1) of Article I in the given complex embedding**, in the form of the
historical statement `I4Base.A1` (`Conclusion`: convergence, values, rank and
ideal at `α`, functional degree). -/
theorem complex (hs : PrimeSet S)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (Width.diffSpace P) ≤ 2) (hx : InDisc α) :
    I4Base.Conclusion f α := by
  choose pre dvd using fun i => prefixOf hs (hP i) (hz i) (hr i)
  obtain ⟨T, sub, ht, a, sol, hQ⟩ := effectiveDataOf hs pre hz
  have dvdT (i : I) : (a i).Q ∣ widen sub (P i) := by
    rw [hQ i]
    exact map_dvd _ (dvd i)
  exact ⟨localComplex ht sol hx a ((dim_le P hP sub a dvdT).trans hd),
    I4Base.PrintedFace.functionalDegree hs fun i => ⟨hs, hz i, P i, hP i, hr i⟩⟩

/-- Proposition `diffspan` of Article I, with the reduced denominators of the symbol
entries. For the normal-form data built on the operators: (i) the denominator of
every reduced presentation of an entry of a symbol divides the operator (Lemma
`seed`); (ii) every polynomial with nonzero constant term that divides `∏ᵢ Pᵢ`,
in particular the normalized least common multiple `Δ` of all reduced
denominators, has support spanning at most `dim L` dimensions. -/
theorem diffspan (hs : PrimeSet S) (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i))) :
    ∃ (T : Alphabet) (sub : S ⊆ T), PrimeSet T ∧
      ∃ a : ∀ i, Effective.Data T (f i), (∀ i, SolutionOn T (f i)) ∧
      (∀ i j (den num : MvPolynomial T K), (den : RowRing T) * (a i).U j = num →
          IsRelPrime den num → den ∣ widen sub (P i)) ∧
      ∀ Δ : MvPolynomial T K, MvPolynomial.constantCoeff Δ ≠ 0 →
          Δ ∣ ∏ i, widen sub (P i) →
          BetaI.Bridge.dim Δ.support ≤ Module.finrank ℚ (Width.diffSpace P) := by
  choose pre dvd using fun i => prefixOf hs (hP i) (hz i) (hr i)
  obtain ⟨T, sub, ht, a, sol, hQ⟩ := effectiveDataOf hs pre hz
  have dvdT (i : I) : (a i).Q ∣ widen sub (P i) := by
    rw [hQ i]
    exact map_dvd _ (dvd i)
  refine ⟨T, sub, ht, a, sol, fun i j den num eq red => ?_, fun Δ h0 hΔ => ?_⟩
  · exact ((BetaI.Symbols.clears_iff eq red).mp ⟨(a i).N j, (a i).row j⟩).trans (dvdT i)
  · have h := dim_le_of_dvd P hP sub (fun _ : Unit => Δ) (fun _ => hΔ) (fun _ => h0)
    simpa only [Finset.univ_unique, Finset.singleton_biUnion] using h

/-- Theorem A(1) of Article I with one alphabet per function, as printed
(`Pᵢ ∈ K[X_p : p ∈ Sᵢ]`). Exponent vectors are read in `ℚ^S` for the union `S`
of the alphabets, after widening each operator. -/
theorem atPlaceVarying {E : Type} [Field E] [NumberField E] (A : I → Alphabet)
    (hs : ∀ i, PrimeSet (A i)) (P : ∀ i, MvPolynomial (A i) K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp (A i) (P i) (f i)))
    (hd : Module.finrank ℚ (Width.diffSpace fun i =>
      widen (subset_biUnion_of_mem A (mem_univ i)) (P i)) ≤ 2)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FaceLocalBound φ f α ∧ R1.functionalDegree f = ↑(classRank f) := by
  have hS : PrimeSet (univ.biUnion A) := fun p hp => by
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hp
    exact hs i p h
  refine atPlace hS (fun i => widen (subset_biUnion_of_mem A (mem_univ i)) (P i))
    (fun i h => hP i (rename_injective _ (includePrime_injective _) (by rw [map_zero]; exact h)))
    hz (fun i => ?_) hd v φ nz lt
  rw [widenAction (hs i) hS _ _ (hz i)]
  exact hr i

/-- **Theorem A(1) of Article I as printed**: one alphabet `Sᵢ` per function, the
exponent differences read in `ℚ^S` with `S = ⋃ Sᵢ`, conclusion in the given
complex embedding. -/
theorem complexVarying (A : I → Alphabet) (hs : ∀ i, PrimeSet (A i))
    (P : ∀ i, MvPolynomial (A i) K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp (A i) (P i) (f i)))
    (hd : Module.finrank ℚ (Width.diffSpace fun i =>
      widen (subset_biUnion_of_mem A (mem_univ i)) (P i)) ≤ 2) (hx : InDisc α) :
    I4Base.Conclusion f α := by
  have hS : PrimeSet (univ.biUnion A) := fun p hp => by
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hp
    exact hs i p h
  refine complex hS (fun i => widen (subset_biUnion_of_mem A (mem_univ i)) (P i))
    (fun i h => hP i (rename_injective _ (includePrime_injective _) (by rw [map_zero]; exact h)))
    hz (fun i => ?_) hd hx
  rw [widenAction (hs i) hS _ _ (hz i)]
  exact hr i

/-- The original two-prime theorem, Theorem A(1) of an earlier edition of Article I, as a special case:
over an alphabet of at most two primes the difference space has dimension at
most two. Same type as `I4R4Final.first`. -/
theorem twoPrimes : I4Base.A1 := by
  intro T ht size x hx J _ g sol
  have hz : ∀ j, PowerSeries.constantCoeff (g j) = 0 := fun j => (sol j).2.1
  choose P hP hr using fun j => (sol j).2.2
  refine complex ht P hP hz hr ?_ hx
  calc Module.finrank ℚ (Width.diffSpace P) ≤ Fintype.card T :=
        Width.finrank_diffSpace_le_card P
    _ = T.card := Fintype.card_coe T
    _ ≤ 2 := size

omit [Fintype I] in
/-- The hypothesis of A(1) when only two variables occur in the operators (the
operators involve at most two primes of a possibly larger alphabet). -/
theorem twoVariables (P : I → MvPolynomial S K) (p q : S)
    (h : ∀ i, ∀ a ∈ (P i).support, ∀ j, a j ≠ 0 → j = p ∨ j = q) :
    Module.finrank ℚ (Width.diffSpace P) ≤ 2 := by
  let W : Submodule ℚ (S → ℚ) :=
    Submodule.span ℚ (Set.range ![Pi.single p (1 : ℚ), Pi.single q (1 : ℚ)])
  have mem (i : I) (a : Expn S) (ha : a ∈ (P i).support) : Width.vec a ∈ W := by
    rw [Width.vec_eq_sum]
    refine W.sum_mem fun j _ => ?_
    by_cases hj : a j = 0
    · simp [hj]
    · rcases h i a ha j hj with rfl | rfl
      · exact W.smul_mem _ (Submodule.subset_span ⟨0, by simp⟩)
      · exact W.smul_mem _ (Submodule.subset_span ⟨1, by simp⟩)
  have le : Width.diffSpace P ≤ W := by
    refine iSup_le fun i => ?_
    rw [Width.diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact W.sub_mem (mem i x hx) (mem i y hy)
  calc Module.finrank ℚ (Width.diffSpace P) ≤ Module.finrank ℚ W := Submodule.finrank_mono le
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card (R := ℚ) _
    _ = 2 := Fintype.card_fin 2

omit [Fintype I] in
/-- The hypothesis of A(1) when every operator is a polynomial in two monomials
`X^β` and `X^β'`, that is, an operator `Q(V_b, V_b')` with `b = s(β)`,
`b' = s(β')`, written out as an element of `K[X_p : p ∈ S]`. The condition that
the operator be nonzero is the hypothesis `Pᵢ ≠ 0` of `atPlace`. -/
theorem twoMonomials (P : I → MvPolynomial S K) (β β' : Expn S)
    (h : ∀ i, ∀ a ∈ (P i).support, ∃ m n : ℕ, a = m • β + n • β') :
    Module.finrank ℚ (Width.diffSpace P) ≤ 2 := by
  let W : Submodule ℚ (S → ℚ) := Submodule.span ℚ (Set.range ![Width.vec β, Width.vec β'])
  have mem (i : I) (a : Expn S) (ha : a ∈ (P i).support) : Width.vec a ∈ W := by
    obtain ⟨m, n, rfl⟩ := h i a ha
    have e : Width.vec (m • β + n • β') = (m : ℚ) • Width.vec β + (n : ℚ) • Width.vec β' := by
      ext j
      simp [Width.vec]
    rw [e]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, by simp⟩))
      (W.smul_mem _ (Submodule.subset_span ⟨1, by simp⟩))
  have le : Width.diffSpace P ≤ W := by
    refine iSup_le fun i => ?_
    rw [Width.diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact W.sub_mem (mem i x hx) (mem i y hy)
  calc Module.finrank ℚ (Width.diffSpace P) ≤ Module.finrank ℚ W := Submodule.finrank_mono le
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card (R := ℚ) _
    _ = 2 := Fintype.card_fin 2

/-- Corollary `twodirections` of Article I in the form (ii) of Proposition
`twoforms`: the hypothesis is on the sum of the spans of the supports of the
given denominators (each with nonzero constant term, not necessarily reduced),
and no least common multiple is formed. -/
theorem ofDenominators {E : Type} [Field E] [NumberField E] {L : ArticleI.Labels}
    (hs : PrimeSet S) (A : I → L → RowRing S) (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    (hd : Module.finrank ℚ ↥((⨆ k : I × L,
      Submodule.span ℚ (Width.vec '' ((den k.1 k.2).support : Set (Expn S)))) :
        Submodule ℚ (S → ℚ)) ≤ 2)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) :
    FaceLocalBound φ (fun i => I4Base.Operators.action hs (A i)) α := by
  let d : I × L → MvPolynomial S K := fun k => den k.1 k.2
  let prd := ∏ k, d k
  have c0 : constantCoeff prd ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => h0 k.1 k.2
  let D := C (constantCoeff prd)⁻¹ * prd
  have unit : constantCoeff D = 1 := by
    simp only [D, map_mul, constantCoeff_C]
    exact inv_mul_cancel₀ c0
  have dvdprd : D ∣ prd := ⟨C (constantCoeff prd), by
    simp only [D]
    rw [mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]⟩
  have div (i : I) (j : L) : den i j ∣ D :=
    (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j))).mul_left _
  have dne (k : I × L) : d k ≠ 0 := by
    intro e
    exact h0 k.1 k.2 (by simp only [d] at e; rw [e, map_zero])
  have hd' : BetaI.Bridge.dim D.support ≤ 2 := by
    refine le_trans (Submodule.finrank_mono ?_) hd
    change Submodule.span ℚ (Width.vec '' (D.support : Set (Expn S))) ≤ _
    rw [Submodule.span_le]
    rintro w ⟨b, hb, rfl⟩
    have h := Width.mem_diffSpace_of_dvd d dne dvdprd (by rw [unit]; exact one_ne_zero) hb
    have e : Width.diffSpace d = (⨆ k : I × L,
        Submodule.span ℚ (Width.vec '' ((den k.1 k.2).support : Set (Expn S))) :
          Submodule ℚ (S → ℚ)) :=
      iSup_congr fun k => Width.diffSpan_eq_span (h0 k.1 k.2)
    rw [e] at h
    exact h
  exact BetaI.Symbols.ofFractions hs A den num eq D unit div hd' v φ nz lt

end
end CandidateI.A1
