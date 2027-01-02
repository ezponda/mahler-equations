import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Orbits.SingleOrbit

/-!
# Article I, Corollary 17.3: the contracting places of `3/2` and of `2/3`

Printed text (`question.tex`, after Corollary 17.3): "For instance `3/2` contracts only at `3`, so the rank formula holds
at the `3`-adic place for every finite prime set and every list. For `2/3` the real and `2`-adic places contract and
cannot be exchanged by these operations."

A place of `ℚ` is `v : Place ℚ`, infinite (`.inl`) or finite (`.inr`), and `mag v a` is the absolute value of `a` at
`v`. The `p`-adic place is the finite place `w` with `w p < 1`: there is exactly one (`exists_unique_place`), and
`small_iff_padic` identifies its absolute value with the `p`-adic one, up to a power.

* `threeHalves_contracts`, `threeHalves_unique`: `3/2` contracts at the `3`-adic place and at no other place.
* `twoThirds_contracts`, `twoThirds_places`: `2/3` contracts at the real place and at the `2`-adic place, and at no other
  place.
* `threeHalves_image`: the same for the images of `3/2` in the completed algebraic closures.
* `norm_image`: every image of a rational number in the completed algebraic closure at `v` has the absolute value of `v`.
* `threeHalves_rank`: the rank formula and the ideal of relations at every contracting image of `3/2`.

The last clause of the printed text, that the two places of `2/3` cannot be exchanged, is `twoThirds_not_exchanged` in
`CandidateI/Values/Closing.lean`. `twoThirds_two_places` records that the hypothesis of Corollary 17.3 fails for `2/3`.
The assertions on places use no external input; `threeHalves_rank` uses input (a) through
`CandidateI.Orbits.SingleOrbit.threeHalves`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript NumberField I4Descenso I4Base.Operators
open CandidateI.Orbits
open scoped Classical

namespace CandidateI.Values
noncomputable section

/-! ### The places of `ℚ` -/

/-- A finite place of `ℚ` is small at `p` exactly when its absolute value is the `p`-adic one, up to equivalence. -/
theorem small_iff_padic {p : ℕ} [Fact p.Prime] (w : FinitePlace ℚ) :
    w (p : ℚ) < 1 ↔ w.1.IsEquiv (Rat.AbsoluteValue.padic p) := by
  have same : LocalFields.restrict w = w.1 := by
    ext q
    rfl
  constructor
  · intro h
    obtain ⟨p', hp', e⟩ := LocalFields.exists_padic w
    rw [same] at e
    obtain rfl : p' = p := by
      by_contra ne
      have small' := e.lt_one_iff.mp h
      rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_of_prime_of_ne ne] at small'
      norm_num at small'
    exact e
  · intro e
    refine e.lt_one_iff.mpr ?_
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_p_lt_one (Fact.out : p.Prime).one_lt

/-- There is exactly one finite place of `ℚ` over each prime. -/
theorem exists_unique_place {p : ℕ} (hp : p.Prime) : ∃! w : FinitePlace ℚ, w (p : ℚ) < 1 := by
  obtain ⟨w, hw⟩ := LocalFields.exists_place hp
  exact ⟨w, hw, fun w' hw' => SingleOrbit.place_eq hp w' w hw' hw⟩

/-- `ℚ` has one infinite place. -/
theorem infinite_eq (v v' : InfinitePlace ℚ) : v = v' := by
  rw [← InfinitePlace.mk_embedding v, ← InfinitePlace.mk_embedding v',
    Subsingleton.elim v.embedding v'.embedding]

/-- The infinite place is the usual absolute value. -/
theorem infinite_apply (v : InfinitePlace ℚ) (q : ℚ) : v q = |(q : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, eq_ratCast, Complex.norm_ratCast]

/-- A finite place is not small at two coprime numbers. -/
theorem eq_one_of_coprime (w : FinitePlace ℚ) {m n : ℕ} (co : m.Coprime n) (h : w (m : ℚ) < 1) :
    w (n : ℚ) = 1 := by
  refine le_antisymm (LocalFields.natCast_le_one w n) (not_lt.mp fun hn => ?_)
  have bez : (1 : ℚ) = (m : ℚ) * (m.gcdA n : ℚ) + (n : ℚ) * (m.gcdB n : ℚ) := by
    have e := Nat.gcd_eq_gcd_ab m n
    rw [co.gcd_eq_one] at e
    exact_mod_cast e
  have int (z : ℤ) : w (z : ℚ) ≤ 1 := by
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · exact_mod_cast LocalFields.natCast_le_one w k
    · push_cast
      rw [map_neg_eq_map]
      exact LocalFields.natCast_le_one w k
  have small (a : ℕ) (z : ℤ) (ha : w (a : ℚ) < 1) : w ((a : ℚ) * (z : ℚ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (apply_nonneg w _) (int z)).trans_lt ha
  have one : w (1 : ℚ) < 1 := by
    rw [bez]
    exact (map_add_le_max w _ _).trans_lt (max_lt (small m _ h) (small n _ hn))
  rw [map_one] at one
  exact lt_irrefl _ one

/-- At a finite place a quotient of coprime numbers is small exactly when the numerator is. -/
theorem finite_quotient (w : FinitePlace ℚ) {m n : ℕ} (co : m.Coprime n) (n0 : n ≠ 0) :
    w ((m : ℚ) / n) < 1 ↔ w (m : ℚ) < 1 := by
  have pn : 0 < w (n : ℚ) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr n0)
  rw [map_div₀, div_lt_one pn]
  constructor
  · intro h
    exact h.trans_le (LocalFields.natCast_le_one w n)
  · intro h
    rwa [eq_one_of_coprime w co h]

/-- Every image of a rational number in the completed algebraic closure at `v` has the absolute value of `v`. -/
theorem norm_image (v : Place ℚ) (σ : K →+* evaluationField v) (q : ℚ) : ‖σ (q : K)‖ = mag v q := by
  have h := norm_evaluationPoint defaultPlaceRealization (v := v) (j := algebraMap ℚ K) (σ := σ)
    (Subsingleton.elim _ _) q
  rwa [eq_ratCast] at h

/-! ### The two examples -/

/-- **"`3/2` contracts only at `3`"** (after Corollary 17.3): a place `v` of `ℚ` satisfies `|3/2|_v < 1` if and only if
it is the `3`-adic place.
Uses: none. Difference: none. -/
theorem threeHalves_contracts (v : Place ℚ) :
    mag v (3 / 2) < 1 ↔ ∃ w : FinitePlace ℚ, v = .inr w ∧ w 3 < 1 := by
  cases v with
  | inl v =>
    change v (3 / 2) < 1 ↔ _
    rw [infinite_apply]
    constructor
    · intro h
      norm_num [abs_of_pos] at h
    · rintro ⟨w, h, -⟩
      exact absurd h Sum.inl_ne_inr
  | inr v =>
    change v (3 / 2) < 1 ↔ _
    have h := finite_quotient v (m := 3) (n := 2) (by norm_num) two_ne_zero
    push_cast at h
    rw [h]
    exact ⟨fun h => ⟨v, rfl, h⟩, fun ⟨w, e, h⟩ => Sum.inr_injective e ▸ h⟩

/-- The same for the images of `3/2` in the completed algebraic closures. -/
theorem threeHalves_image (v : Place ℚ) (σ : K →+* evaluationField v) :
    ‖σ (3 / 2)‖ < 1 ↔ ∃ w : FinitePlace ℚ, v = .inr w ∧ w 3 < 1 := by
  have h := norm_image v σ (3 / 2)
  push_cast at h
  rw [h]
  exact threeHalves_contracts v

/-- `3/2` has exactly one contracting place. -/
theorem threeHalves_unique : ∃! v : Place ℚ, mag v (3 / 2) < 1 := by
  obtain ⟨w, hw, uniq⟩ := exists_unique_place Nat.prime_three
  refine ⟨.inr w, (threeHalves_contracts _).mpr ⟨w, rfl, by exact_mod_cast hw⟩, fun v hv => ?_⟩
  obtain ⟨w', rfl, h⟩ := (threeHalves_contracts v).mp hv
  exact congrArg Sum.inr (uniq w' (by exact_mod_cast h))

/-- **"For `2/3` the real and `2`-adic places contract"** (after Corollary 17.3): a place `v` of `ℚ` satisfies
`|2/3|_v < 1` if and only if it is the real place or the `2`-adic place.
Uses: none. Difference: the printed sentence names the two places; that there is no other one is also proved. -/
theorem twoThirds_contracts (v : Place ℚ) :
    mag v (2 / 3) < 1 ↔ (∃ w : InfinitePlace ℚ, v = .inl w) ∨
      ∃ w : FinitePlace ℚ, v = .inr w ∧ w 2 < 1 := by
  cases v with
  | inl v =>
    change v (2 / 3) < 1 ↔ _
    rw [infinite_apply]
    refine ⟨fun _ => Or.inl ⟨v, rfl⟩, fun _ => ?_⟩
    norm_num [abs_of_pos]
  | inr v =>
    change v (2 / 3) < 1 ↔ _
    have h := finite_quotient v (m := 2) (n := 3) (by norm_num) three_ne_zero
    push_cast at h
    rw [h]
    refine ⟨fun h => Or.inr ⟨v, rfl, h⟩, ?_⟩
    rintro (⟨w, e⟩ | ⟨w, e, h⟩)
    · exact absurd e Sum.inr_ne_inl
    · exact Sum.inr_injective e ▸ h

/-- The contracting places of `2/3` are exactly two: the real one and the `2`-adic one. -/
theorem twoThirds_places : ∃ (r : InfinitePlace ℚ) (w : FinitePlace ℚ), w 2 < 1 ∧
    {v : Place ℚ | mag v (2 / 3) < 1} = {.inl r, .inr w} ∧
      {v : Place ℚ | mag v (2 / 3) < 1}.ncard = 2 := by
  obtain ⟨w, hw, uniq⟩ := exists_unique_place Nat.prime_two
  have hw' : w 2 < 1 := by exact_mod_cast hw
  have set : {v : Place ℚ | mag v (2 / 3) < 1} = {.inl (Classical.arbitrary (InfinitePlace ℚ)), .inr w} := by
    ext v
    rw [Set.mem_ofPred_eq, twoThirds_contracts, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨u, rfl⟩ | ⟨u, rfl, h⟩)
      · exact Or.inl (congrArg Sum.inl (infinite_eq _ _))
      · exact Or.inr (congrArg Sum.inr (uniq u (by exact_mod_cast h)))
    · rintro (rfl | rfl)
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨w, rfl, hw'⟩
  refine ⟨_, w, hw', set, ?_⟩
  rw [set]
  exact Set.ncard_pair Sum.inl_ne_inr

/-- The contracting images of `2/3` lie over two different places, so the second assertion of Corollary 17.3 does not
apply to `2/3`. -/
theorem twoThirds_two_places : ∃ (v v' : Place ℚ) (σ : K →+* evaluationField v)
    (σ' : K →+* evaluationField v'), ‖σ (2 / 3)‖ < 1 ∧ ‖σ' (2 / 3)‖ < 1 ∧ v ≠ v' := by
  obtain ⟨r, w, -, set, -⟩ := twoThirds_places
  have small (v : Place ℚ) (hv : v ∈ ({.inl r, .inr w} : Set (Place ℚ))) :
      ∃ σ : K →+* evaluationField v, ‖σ (2 / 3)‖ < 1 := by
    rw [← set] at hv
    obtain ⟨σ, -⟩ := evaluationEmbedding v (algebraMap ℚ K)
    refine ⟨σ, ?_⟩
    have h := norm_image v σ (2 / 3)
    push_cast at h
    rw [h]
    exact hv
  obtain ⟨σ, h⟩ := small (.inl r) (Or.inl rfl)
  obtain ⟨σ', h'⟩ := small (.inr w) (Or.inr rfl)
  exact ⟨_, _, σ, σ', h, h', Sum.inl_ne_inr⟩

/-- **"So the rank formula holds at the `3`-adic place for every finite prime set and every list"** (after Corollary
17.3). The number `3/2` has a contracting image in the completed algebraic closure at `v` only if `v` is the `3`-adic
place, and then all its images contract; there the rank and the ideal are those of Theorem 2.1, for every finite set of
primes and every finite list of symbols.
Uses: input (a), through `SingleOrbit.threeHalves`. Difference: none. -/
theorem threeHalves_rank [ExternalInput.Evertse] (v : Place ℚ) (σ : K →+* evaluationField v) :
    (‖σ (3 / 2)‖ < 1 ↔ ∃ w : FinitePlace ℚ, v = .inr w ∧ w 3 < 1) ∧
    (‖σ (3 / 2)‖ < 1 → ∀ (S : Alphabet) (hS : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
      (B : I → L → RowRing S), (∀ i j, RegularOperator S (B i j)) →
      let _ := σ.toAlgebra
      ∃ y : I → evaluationField v,
        (∀ i, I4Contacto.Absolute σ (σ (3 / 2)) (action hS (B i)) (y i)) ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
          (I4Base.Operators.classRank B : Cardinal) ∧
        RingHom.ker (MvPolynomial.aeval y :
            MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
          Ideal.span (Thin.Final.idealForms B (3 / 2))) := by
  have iff := threeHalves_image v σ
  refine ⟨iff, fun lt S hS L I _ B reg => ?_⟩
  obtain ⟨w, rfl, h3⟩ := iff.mp lt
  exact SingleOrbit.threeHalves w h3 σ S hS L I B reg

end
end CandidateI.Values
