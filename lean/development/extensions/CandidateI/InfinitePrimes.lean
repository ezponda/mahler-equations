import CandidateI.InfinitePrimes.Places
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Corollary 1.3 (infinite sets of primes) and the sentence of the abstract on continuum many sums

The set `P` is chosen before the point, the place and the embeddings. The part on the series `T_S` uses neither published input: `abstract_infinite_subsums` states it alone,
in the given complex embedding, with the number of sums.
-/

set_option autoImplicit false

noncomputable section

open ArticleI I4Descenso CandidateI.Printed CandidateI.InfinitePrimes Cardinal
open scoped Classical IntermediateField

namespace CandidateI.Direct

/-- **Corollary 1.3** (Infinite prime sets; label `infiniteprimes`). `Large P`: `P` is a set of primes, its upper density relative to the primes is one and `∑_{p ∈ P} 1/p = ∞`.
The families are indexed by `Index P`, the nonempty sets `S` of primes with `S \ P` finite. `Separate P φ (φ α) b` says that the values `G_S(α)` (`b = false`), or `T_S(α)`
(`b = true`), are algebraically independent over `K`, where `K` is embedded by `φ`; `Joint P φ (φ α)` says it of the two families together.
The clauses, for one `P` and every nonzero algebraic `α`:
(1) each family, at every place of `ℚ(α)` and for every embedding `φ` of `K` in the field of that place with `|φ(α)| < 1`;
(2) both together at one contracting place, if there is one, for embeddings `σ v` fixed in advance that extend the one of `ℚ(α)`;
(3) the same when only the existence of a contracting place is given: the embedding is part of the conclusion;
(4) both together in the given complex embedding, under the condition of Theorem A (2);
(5) the family `T_S` in the given complex embedding, if `|α| < 1`. It is a case of (1);
(6) both together at `α = 1/b`, `b ≥ 2` an integer.
Uses: input (a) for the joint statements (2), (3), (4), (6), and input (b) for the family `G_S` in (1). The choice of `P` uses neither (`InfinitePrimes.exists_selected`), and
neither does the family `T_S` in (1) and (5) (`InfinitePrimes.finite_T_place`, `InfinitePrimes.separate_complex_T`).
Difference: in (1) the embedding is arbitrary; the article fixes one. -/
theorem corollary_1_3 [ExternalInput.Evertse] [ExternalInput.Logarithms] :
    ∃ P : Set ℕ, Large P ∧
      (∀ α : K, α ≠ 0 →
        (∀ (v : Place ℚ⟮α⟯) (φ : K →+* evaluationField v), ‖φ α‖ < 1 →
          ∀ b : Bool, Separate P φ (φ α) b) ∧
        (∀ (r : PlaceRealization ℚ⟮α⟯)
          (σ : (v : Place ℚ⟮α⟯) → K →+* evaluationField v),
          (∀ v (x : ℚ⟮α⟯), σ v (x : K) = r.inclusion v (completionEmbedding v x)) →
          (∃ v, ‖σ v α‖ < 1) → ∃ v, ‖σ v α‖ < 1 ∧ Joint P (σ v) (σ v α)) ∧
        ((∃ v : Place ℚ⟮α⟯, mag v (pointGenerator α) < 1) →
          ∃ (v : Place ℚ⟮α⟯) (φ : K →+* evaluationField v),
            (∀ x : ℚ⟮α⟯, φ (x : K) = evaluationInclusion v (completionEmbedding v x)) ∧
            mag v (pointGenerator α) < 1 ∧ ‖φ α‖ < 1 ∧ Joint P φ (φ α)) ∧
        (‖embed α‖ < 1 → (∃ e : ℕ, 1 ≤ e ∧ PisotSalem α e) → Joint P embed (embed α)) ∧
        (‖embed α‖ < 1 → Separate P embed (embed α) true)) ∧
      (∀ b : ℤ, 2 ≤ b → Joint P embed (1 / (b : ℂ))) := by
  obtain ⟨P, large, sel⟩ := exists_selected
  refine ⟨P, large, fun α nz => ⟨separate_at sel nz, ?_, joint_exists sel nz, ?_, separate_complex_T sel nz⟩,
    joint_reciprocal sel⟩
  · rintro r σ ext ⟨v, hv⟩
    exact joint_common sel nz r σ ext v hv
  · rintro lt ⟨e, he, ps⟩
    exact joint_complex sel nz lt e he ps

/-- **Before Corollary 1.3**: for an arbitrary set `S` of primes, the coefficient of `z^n` in `G_S` (`b = false`) or in `T_S` (`b = true`) depends only on which prime divisors of `n`
belong to `S`. -/
theorem coefficient_of_prime_divisors (b : Bool) {S S' : Set ℕ} {n : ℕ}
    (h : ∀ p, p.Prime → p ∣ n → (p ∈ S ↔ p ∈ S')) : count b S n = count b S' n := by
  cases b
  · have e : n.primeFactors.filter (· ∈ S) = n.primeFactors.filter (· ∈ S') :=
      Finset.filter_congr fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    simp [count, e]
  · have e : (n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S) =
        n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S' :=
      Finset.filter_congr fun d hd => forall_congr' fun p => imp_congr_right fun hp =>
        imp_congr_right fun pd => h p hp (pd.trans (Nat.dvd_of_mem_divisors hd))
    exact congrArg Finset.card e

/-- A set of primes with divergent sum of reciprocals has `2^ℵ₀` nonempty subsets. -/
theorem card_nonempty_subsets {P : Set ℕ} (h : Large P) :
    #{S : Set ℕ // S.Nonempty ∧ S ⊆ P} = 𝔠 := by
  have inf : P.Infinite := fun fin => h.2.2 (by
    have := fin.to_subtype
    exact Summable.of_finite)
  obtain ⟨q, hq⟩ := inf.nonempty
  have inf' : (P \ {q}).Infinite := inf.sdiff (Set.finite_singleton q)
  refine le_antisymm ?_ ?_
  · calc #{S : Set ℕ // S.Nonempty ∧ S ⊆ P} ≤ #(Set ℕ) := mk_subtype_le _
      _ = 𝔠 := by rw [mk_set, mk_nat, two_power_aleph0]
  · have := inf'.to_subtype
    have card : #(Set ↥(P \ {q})) = 𝔠 := by rw [mk_set, mk_eq_aleph0, two_power_aleph0]
    rw [← card]
    refine mk_le_of_injective (f := fun A : Set ↥(P \ {q}) =>
      (⟨insert q (Subtype.val '' A), Set.insert_nonempty _ _,
        Set.insert_subset hq (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)⟩ : {S : Set ℕ // S.Nonempty ∧ S ⊆ P})) ?_
    intro A B e
    have e' : insert q (Subtype.val '' A) = insert q (Subtype.val '' B) := congrArg Subtype.val e
    have no (C : Set ↥(P \ {q})) : q ∉ Subtype.val '' C := by
      rintro ⟨x, _, hx⟩
      exact x.2.2 hx
    have e'' : Subtype.val '' A = Subtype.val '' B := by
      rw [← Set.insert_sdiff_self_of_notMem (no A), e', Set.insert_sdiff_self_of_notMem (no B)]
    exact Subtype.val_injective.image_injective e''

/-- **Abstract**, fourth paragraph, last two sentences. There is a set `P` of primes of upper relative density one such that, for every algebraic `α` with `0 < |α| < 1`, the sums
of `α^d / (1 - α^d)` over the integers `d` all of whose prime factors lie in `S` (`Smooth S d`) are algebraically independent over `K` as `S` ranges over all nonempty subsets of `P`.
There are `2^ℵ₀` of these sets (`Cardinal.continuum`). The last clause is the case `α = 1/2`: the sums of `1/(2^d - 1)` over the same `d`, subsums of the Erdős–Borwein series.
Uses: none. -/
theorem abstract_infinite_subsums :
    ∃ P : Set ℕ, Large P ∧ Cardinal.mk {S : Set ℕ // S.Nonempty ∧ S ⊆ P} = Cardinal.continuum ∧
      (∀ α : K, α ≠ 0 → ‖embed α‖ < 1 →
        let u : {S : Set ℕ // S.Nonempty ∧ S ⊆ P} → ℕ → ℂ := fun S d =>
          if Smooth S.val d then embed α ^ d / (1 - embed α ^ d) else 0
        (∀ S, Summable (u S)) ∧ AlgebraicIndependent K fun S => ∑' d, u S d) ∧
      let w : {S : Set ℕ // S.Nonempty ∧ S ⊆ P} → ℕ → ℝ := fun S d =>
        if Smooth S.val d then 1 / ((2 : ℝ) ^ d - 1) else 0
      (∀ S, Summable (w S)) ∧ AlgebraicIndependent K fun S => ((∑' d, w S d : ℝ) : ℂ) := by
  obtain ⟨P, large, sel⟩ := exists_selected
  have main (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
      let u : {S : Set ℕ // S.Nonempty ∧ S ⊆ P} → ℕ → ℂ := fun S d =>
        if Smooth S.val d then embed α ^ d / (1 - embed α ^ d) else 0
      (∀ S, Summable (u S)) ∧ AlgebraicIndependent K fun S => ∑' d, u S d := by
    intro u
    refine ⟨fun S => (hasSum_lambert S.val lt).summable, ?_⟩
    let f : {S : Set ℕ // S.Nonempty ∧ S ⊆ P} → Index P := fun S =>
      ⟨S.val, ⟨S.2.1, fun p hp => large.1 p (S.2.2 hp)⟩, by
        rw [Set.sdiff_eq_empty.mpr S.2.2]
        exact Set.finite_empty⟩
    have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun i : Index P => i.val) e)
    have ind := (separate_complex_T sel nz lt).comp f inj
    have eq (S) : ∑' d, u S d = value (embed α) true S.val := (hasSum_lambert S.val lt).tsum_eq
    simp_rw [eq]
    exact ind
  refine ⟨P, large, card_nonempty_subsets large, main, ?_⟩
  intro w
  have half : embed (1 / 2 : K) = ((1 / 2 : ℝ) : ℂ) := by
    have two : embed (2 : K) = 2 := map_ofNat _ 2
    rw [map_div₀, map_one, two]
    push_cast
    rfl
  have lt : ‖embed (1 / 2 : K)‖ < 1 := by
    rw [half, Complex.norm_real, Real.norm_eq_abs]
    norm_num [abs_of_pos]
  have term (S : {S : Set ℕ // S.Nonempty ∧ S ⊆ P}) (d : ℕ) :
      (if Smooth S.val d then embed (1 / 2 : K) ^ d / (1 - embed (1 / 2 : K) ^ d) else 0) = ((w S d : ℝ) : ℂ) := by
    unfold w
    split_ifs with h
    · have two : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
      have ne : (2 : ℂ) ^ d - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.one_lt_two_pow h.1).ne')
      rw [half]
      push_cast
      rw [one_div, inv_pow]
      field_simp
    · simp
  obtain ⟨sum, ind⟩ := main (1 / 2) (by norm_num) lt
  refine ⟨fun S => ?_, ?_⟩
  · have h := sum S
    simp only [term] at h
    exact Complex.summable_ofReal.mp h
  · simp only [term] at ind
    simpa only [Complex.ofReal_tsum] using ind

end CandidateI.Direct
