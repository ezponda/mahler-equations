import ArticleOne.BCorollary

/-!
# Corollary `smoothlambert` of Article I-R9 (Lambert sums with restricted prime factors)

For a finite set `S` of primes the printed series is
`T_S(z) = Σ_{d ∈ M_S} z^d/(1-z^d) = Σ_{n ≥ 1} (Π_{p ∈ S} (1 + ν_p(n))) z^n`; `TS S z` is the
second (printed) expression. For a fixed algebraic `α` with `0 < |α| < 1` in the complex
embedding and finitely many distinct nonempty finite sets of primes `S_i`, the values
`T_{S_i}(α)` are algebraically independent over `K` (`smoothlambert`).

Route as printed: the union of the `S_i` is the prime set of Corollary `valuation`
(`I6B.plain_specializes`, stable); the weights are `Π_{p ∈ S_i} (1 + x_p)`; their classes
modulo constants are independent by the unitriangular argument (here with the evaluation at
the points `x_p = 0` for `p ∈ T`, `x_p = -1` otherwise, and a set `S_j` of least size with
nonzero coefficient, instead of the coefficient of `Π_{p ∈ S} x_p` for a maximal `S`).
The whole family follows by finite character (`smoothlambert_all`). Not formalized: the
identity with the Lambert form `Σ_{d ∈ M_S} α^d/(1-α^d)` (first printed expression of `T_S`)
and the instance `α = 1/2` written as `Σ_{d ∈ M_S} 1/(2^d - 1)`.
-/

set_option autoImplicit false
open ArticleI I4Base I4Base.Valuation MvPolynomial

namespace CandidateI.SmoothLambert
noncomputable section

variable {U : Alphabet}

/-- The weight `Π_{p ∈ S} (1 + x_p)` of `T_S`, for `S` a subset of the alphabet `U`. -/
def weight (S : Finset U) : MvPolynomial U K := ∏ p ∈ S, (1 + X p)

theorem eval_weight (S T : Finset U) :
    eval (fun p => if p ∈ T then (0 : K) else -1) (weight S) =
      if ∀ p ∈ S, p ∈ T then 1 else 0 := by
  rw [weight, map_prod]
  have h : ∀ p, eval (fun p => if p ∈ T then (0 : K) else -1) (1 + X p) =
      if p ∈ T then 1 else 0 := by
    intro p
    simp only [map_add, map_one, eval_X]
    split_ifs <;> ring
  by_cases hST : ∀ p ∈ S, p ∈ T
  · rw [ite_eq_left hST]
    exact Finset.prod_eq_one fun p hp => by rw [h p, ite_eq_left (hST p hp)]
  · rw [ite_eq_right hST]
    obtain ⟨p, hp, hpT⟩ : ∃ p ∈ S, p ∉ T := by
      by_contra h'
      exact hST fun p hp => by_contra fun hpT => h' ⟨p, hp, hpT⟩
    exact Finset.prod_eq_zero hp (by rw [h p, ite_eq_right hpT])

/-- The classes of the series with weights `Π_{p ∈ S_i} (1 + x_p)` (distinct nonempty `S_i`)
are linearly independent modulo `K(z)`. -/
theorem weightClasses (hs : PrimeSet U) {ι : Type} [Fintype ι] (S : ι → Finset U)
    (inj : Function.Injective S) (ne : ∀ i, (S i).Nonempty) :
    LinearIndependent K (cl ∘ valuationSeries ∘ fun i => weight (S i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c zero
  have eq : valuationClassMap (∑ j, c j • weight (S j)) = 0 := by
    simpa [map_sum, map_smul, valuationClassMap, valuationSeriesLinear] using zero
  have mem := LinearMap.mem_ker.mpr eq
  rw [valuationClassMap_ker hs] at mem
  obtain ⟨d, hd⟩ := mem
  change C d = ∑ j, c j • weight (S j) at hd
  have key (T : Finset U) : d = ∑ j, c j * (if ∀ p ∈ S j, p ∈ T then 1 else 0) := by
    have h := congrArg (eval (fun p => if p ∈ T then (0 : K) else -1)) hd
    rw [eval_C, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eval, eval_weight]
  have d0 : d = 0 := by
    rw [key ∅]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨p, hp⟩ := ne j
    rw [ite_eq_right (fun h => by simpa using h p hp), mul_zero]
  by_contra hne
  have hex : ∃ i, c i ≠ 0 := by
    by_contra h'
    exact hne fun i => by_contra fun hi => h' ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun i => c i ≠ 0).exists_min_image
    (fun i => (S i).card) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  have hs' := key (S j)
  rw [d0, Finset.sum_eq_single j] at hs'
  · rw [ite_eq_left (fun p hp => hp), mul_one] at hs'
    exact (Finset.mem_filter.1 hj).2 hs'.symm
  · intro k _ hk
    by_cases ck : c k = 0
    · rw [ck, zero_mul]
    · rw [ite_eq_right, mul_zero]
      intro hsub
      have hle := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, ck⟩)
      exact hk (inj (Finset.eq_of_subset_of_card_le (fun p hp => hsub p hp) hle))
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Corollary `smoothlambert` in the alphabet `U`: the weighted values are algebraically
independent. -/
theorem smoothlambert_alphabet (hs : PrimeSet U) {ι : Type} [Fintype ι] (S : ι → Finset U)
    (inj : Function.Injective S) (ne : ∀ i, (S i).Nonempty) {α : K} (ha : InDisc α) :
    AlgebraicIndependent K (fun i => valuationValue (weight (S i)) (embed α)) := by
  let P i := weight (S i)
  obtain ⟨_, y, vals, _, ideal⟩ := I6B.plain_specializes hs P ha
  have e : y = fun i => valuationValue (P i) (embed α) := by
    funext i
    rw [valuationValue_eq_germ]
    exact (vals i).tsum_eq.symm
  rw [generatorsTrivial vals (weightClasses hs S inj ne)] at ideal
  rw [← e]
  exact algebraicIndependent_iff_ker_eq_bot.mpr ideal

/-- The printed series `T_S(z) = Σ_{n ≥ 1} (Π_{p ∈ S} (1 + ν_p(n))) z^n`, as a complex sum. -/
def TS (S : Finset ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else (∏ p ∈ S, (1 + (n.factorization p : ℂ))) * z ^ n

theorem TS_eq (S : Finset ℕ) (hS : S ⊆ U) (z : ℂ) :
    TS S z = valuationValue (weight (S.subtype (· ∈ U))) z := by
  unfold TS valuationValue
  refine tsum_congr fun n => ?_
  split_ifs with h
  · rfl
  · congr 1
    rw [weight, map_prod, map_prod]
    have h1 : ∀ p : U, embed (eval (fun q : U => (n.factorization q.val : K)) (1 + X p)) =
        (fun q : ℕ => 1 + (n.factorization q : ℂ)) p.val := by
      intro p
      simp only [map_add, map_one, eval_X, map_natCast]
    rw [Finset.prod_congr rfl fun p _ => h1 p,
      Finset.prod_subtype_eq_prod_filter (fun q : ℕ => 1 + (n.factorization q : ℂ)),
      Finset.filter_true_of_mem fun p hp => hS hp]

/-- **Corollary `smoothlambert`** (finitely many sets): for `α ∈ K` with `0 < |α| < 1` in the
complex embedding and distinct nonempty finite sets of primes `S_i`, the values `T_{S_i}(α)`
are algebraically independent over `K`. -/
theorem smoothlambert {ι : Type} [Fintype ι] (S : ι → Finset ℕ) (inj : Function.Injective S)
    (ne : ∀ i, (S i).Nonempty) (prime : ∀ i, ∀ p ∈ S i, p.Prime) {α : K} (ha : InDisc α) :
    AlgebraicIndependent K (fun i => TS (S i) (embed α)) := by
  let U : Alphabet := Finset.univ.biUnion S
  have sub (i : ι) : S i ⊆ U := Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
  have hs : PrimeSet U := fun p hp => by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hp
    exact prime i p h
  let S' : ι → Finset U := fun i => (S i).subtype (· ∈ U)
  have inj' : Function.Injective S' := by
    intro i j h
    apply inj
    have e : ((S i).subtype (· ∈ U)).map (Function.Embedding.subtype _) =
        ((S j).subtype (· ∈ U)).map (Function.Embedding.subtype _) := by
      rw [show (S i).subtype (· ∈ U) = (S j).subtype (· ∈ U) from h]
    rwa [Finset.subtype_map, Finset.subtype_map, Finset.filter_true_of_mem fun p hp => sub i hp,
      Finset.filter_true_of_mem fun p hp => sub j hp] at e
  have ne' (i : ι) : (S' i).Nonempty := by
    obtain ⟨p, hp⟩ := ne i
    exact ⟨⟨p, sub i hp⟩, Finset.mem_subtype.2 hp⟩
  have main := smoothlambert_alphabet hs S' inj' ne' ha
  have e : (fun i => TS (S i) (embed α)) =
      fun i => valuationValue (weight (S' i)) (embed α) := by
    funext i
    exact TS_eq (S i) (sub i) (embed α)
  rw [e]
  exact main

/-- **Corollary `smoothlambert`** (the whole family): the values `T_S(α)`, indexed by all
nonempty finite sets of primes `S`, are algebraically independent over `K`. -/
theorem smoothlambert_all {α : K} (ha : InDisc α) :
    AlgebraicIndependent K
      (fun S : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} => TS S.val (embed α)) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  have : Fintype t := ht.fintype
  exact smoothlambert (fun i : t => i.val.val) (fun i j h => Subtype.ext (Subtype.ext h))
    (fun i => i.val.property.1) (fun i => i.val.property.2) ha

end

end CandidateI.SmoothLambert
