import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.OnePlaceFinite
import CandidateI.Orbits.LocalFields

/-!
# Corollary 17.3 of Article I (A single orbit), second assertion

Printed statement (label `singleorbit`): fix an algebraic `α ≠ 0` with at least one contracting place and
consider all its contracting images in completed algebraic closures of the completions of `ℚ`. If all
contracting images lie over the same rational place and any two are related by a continuous local Galois
automorphism followed by multiplication by a root of unity, the rank and ideal conclusions of Theorem 2.1(c)
hold at each of them.

A place of `ℚ` is `w : Place ℚ`, the completed algebraic closure of the completion is `evaluationField w`
(`ℂ` at the infinite place), and an image of `α` is `σ α` for an embedding `σ : K →+* evaluationField w`.

* `orbit_independence`: the statement for the independence of the values.
* `singleorbit_transfer`: Corollary 17.3, second assertion.
* `threeHalves`: the printed example `3/2`, which contracts only at `3`.

The first assertion is `CandidateI.OnePlace.onePlace_printed`. Both use the subspace theorem in the form of
input (a) of the article, through the lemmas of the library that prove `auxiliarySupply` and the prefix
estimate.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript NumberField I4Descenso I4Base.Operators IsDedekindDomain
open scoped Classical

namespace CandidateI.Orbits.SingleOrbit
noncomputable section

section Places

/-- A contracting image of `α` comes from a contracting place of every number field that contains `α`. -/
theorem exists_contracting {K₀ : Type} [Field K₀] [NumberField K₀] (j : K₀ →+* K) (α : K₀) {w : Place ℚ}
    (σ : K →+* evaluationField w) (lt : ‖σ (j α)‖ < 1) : ∃ v : Place K₀, mag v α < 1 := by
  cases w with
  | inl w =>
    refine ⟨.inl (InfinitePlace.mk ((σ : K →+* ℂ).comp j)), ?_⟩
    rw [← norm_completionEmbedding]
    exact (InfinitePlace.norm_embedding_eq _ α).trans_lt lt
  | inr w =>
    obtain ⟨n, nz, hn⟩ := LocalFields.exists_small w
    obtain ⟨v, hv⟩ := LocalFields.exists_place_of_embedding (E := FiniteEvaluationField w)
      ((σ : K →+* FiniteEvaluationField w).comp j) ⟨n, nz, (LocalFields.norm_natCast w n).trans_lt hn⟩
    refine ⟨.inr v, ?_⟩
    rw [← norm_completionEmbedding]
    exact (FinitePlace.norm_embedding_eq v α).trans_lt ((hv α).mp lt)

/-- Every place of a number field lies over a place of `ℚ`, with a continuous homomorphism between the
completed algebraic closures that multiplies `log ‖ ‖` by a positive constant. -/
theorem exists_comparison {L : Type} [Field L] [NumberField L] (v : Place L) :
    ∃ (w : Place ℚ) (ι : evaluationField w →+* evaluationField v) (c : ℝ),
      0 < c ∧ Continuous ι ∧ ∀ x, ‖ι x‖ = ‖x‖ ^ c := by
  cases v with
  | inl v =>
    exact ⟨.inl (Classical.arbitrary (InfinitePlace ℚ)), (RingHom.id ℂ : ℂ →+* ℂ), 1, one_pos,
      continuous_id, fun x => (Real.rpow_one _).symm⟩
  | inr v =>
    obtain ⟨w, ι, c, cp, cont, h⟩ := LocalFields.exists_comparison v
    exact ⟨.inr w, ι, c, cp, cont, h⟩

/-- **Corollary 17.3**, second assertion, for the independence of the values. Uses: input (a). -/
theorem orbit_independence [ExternalInput.Evertse] (α : K) (nz : α ≠ 0)
    (one : ∀ (w w' : Place ℚ) (σ : K →+* evaluationField w) (σ' : K →+* evaluationField w'),
      ‖σ α‖ < 1 → ‖σ' α‖ < 1 → w = w')
    (related : ∀ (w : Place ℚ) (σ σ' : K →+* evaluationField w), ‖σ α‖ < 1 → ‖σ' α‖ < 1 →
      ∃ τ : evaluationField w →+* evaluationField w, Continuous τ ∧
        ∃ ζ : evaluationField w, (∃ e : ℕ, 0 < e ∧ ζ ^ e = 1) ∧ σ' α = ζ * τ (σ α))
    (w : Place ℚ) (σ : K →+* evaluationField w) (lt : ‖σ α‖ < 1) (I : Type) [Fintype I] :
    Specialization.IndependenceFor σ α I := by
  let j := pointInclusion α
  let a := pointGenerator α
  have an : a ≠ 0 := fun z => nz (congrArg Subtype.val z)
  obtain ⟨v₀, initial⟩ := exists_contracting j a σ lt
  choose s hs using fun v : Place (pointField α) => evaluationEmbedding v j
  obtain ⟨v, small, ind⟩ := OnePlace.commonPlace defaultPlaceRealization j a an v₀ initial s hs
    auxiliarySupply
  have small' : ‖s v α‖ < 1 := (norm_evaluationPoint defaultPlaceRealization (hs v) a).trans_lt small
  obtain ⟨w', ι, c, cp, cont, hι⟩ := exists_comparison v
  obtain ⟨s₁, _⟩ := evaluationEmbedding w' (algebraMap ℚ K)
  obtain ⟨τ, hτ⟩ := Transport.exists_relabel (ι.comp s₁) (s v)
  let s₀ : K →+* evaluationField w' := s₁.comp τ.toRingHom
  have comp : ι.comp s₀ = s v := hτ
  have lt₀ : ‖s₀ α‖ < 1 := by
    have h : ‖s₀ α‖ ^ c < 1 := by
      rw [← hι]
      exact (congrArg norm (DFunLike.congr_fun comp α)).trans_lt small'
    exact (Real.rpow_lt_one_iff' (norm_nonneg _) cp).mp h
  have ind₀ : Specialization.IndependenceFor s₀ α I :=
    Transport.descend s₀ ι cont lt₀ (comp ▸ ind I)
  obtain rfl : w' = w := one w' w s₀ σ lt₀ lt
  obtain ⟨ψ, contψ, ζ, ⟨e, ep, root⟩, eq⟩ := related w' s₀ σ lt₀ lt
  obtain ⟨b, hb, val⟩ := Transport.exists_root σ ep root
  exact Transport.transport ep hb s₀ σ ψ contψ (by rw [val, eq]) lt₀ ind₀

/-- **Corollary 17.3** (A single orbit; label `singleorbit`), second assertion. Let `α ≠ 0` be algebraic.
Suppose that all contracting images of `α` in the completed algebraic closures `evaluationField w` of the
completions of `ℚ` lie over one place (`one`), and that any two of them are related by a continuous
automorphism followed by multiplication by a root of unity (`related`). Then the rank and the ideal are as in
Theorem 2.1 at every contracting image, for every finite set of primes and every finite list of symbols.

Difference: the relation in `related` is asked for a continuous ring endomorphism, which includes the
continuous automorphisms; if `α` has no contracting image the statement is empty.
Uses: input (a). -/
theorem singleorbit_transfer [ExternalInput.Evertse] (α : K) (nz : α ≠ 0)
    (one : ∀ (w w' : Place ℚ) (σ : K →+* evaluationField w) (σ' : K →+* evaluationField w'),
      ‖σ α‖ < 1 → ‖σ' α‖ < 1 → w = w')
    (related : ∀ (w : Place ℚ) (σ σ' : K →+* evaluationField w), ‖σ α‖ < 1 → ‖σ' α‖ < 1 →
      ∃ τ : evaluationField w →+* evaluationField w, Continuous τ ∧
        ∃ ζ : evaluationField w, (∃ e : ℕ, 0 < e ∧ ζ ^ e = 1) ∧ σ' α = ζ * τ (σ α))
    (w : Place ℚ) (σ : K →+* evaluationField w) (lt : ‖σ α‖ < 1)
    (S : Alphabet) (hS : PrimeSet S) (L : Labels) (I : Type) [Fintype I] (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) :
    let _ := σ.toAlgebra
    ∃ y : I → evaluationField w,
      (∀ i, I4Contacto.Absolute σ (σ α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (I4Base.Operators.classRank B : Cardinal) ∧
      RingHom.ker (MvPolynomial.aeval y : MvPolynomial I K →ₐ[K] evaluationField w).toRingHom =
        Ideal.span (Thin.Final.idealForms B α) :=
  ⟨_, Thin.Final.values_exist hS B reg σ lt,
    PrincipalNotation.symbolForm hS σ B reg (Specialization.rankAndIdeal σ _
      (fun i => ⟨S, I4Base.Operators.solutions hS B reg i⟩) α lt
      fun J _ => orbit_independence α nz one related w σ lt J)⟩

end Places

section Example

/-- Two finite places of `ℚ` that are small at one prime are equal. -/
theorem place_eq {p : ℕ} (hp : p.Prime) (w w' : FinitePlace ℚ) (h : w (p : ℚ) < 1) (h' : w' (p : ℚ) < 1) :
    w = w' := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, cp, eq⟩ := LocalFields.exists_rpow w w' h h'
  refine LocalFields.place_ext w w' fun a => ?_
  have e := eq (algebraMap (𝓞 ℚ) ℚ a)
  rw [Algebra.algebraMap_self, RingHom.id_apply] at e
  rw [e]
  exact Real.rpow_lt_one_iff' (apply_nonneg _ _) cp

/-- The printed example: `3/2` contracts only at `3`, and there the rank and the ideal are as in Theorem 2.1
for every finite set of primes and every finite list of symbols. Uses: input (a). -/
theorem threeHalves [ExternalInput.Evertse] (w : FinitePlace ℚ) (h3 : w 3 < 1) (σ : K →+* evaluationField (.inr w : Place ℚ))
    (S : Alphabet) (hS : PrimeSet S) (L : Labels) (I : Type) [Fintype I] (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) :
    let _ := σ.toAlgebra
    ∃ y : I → evaluationField (.inr w : Place ℚ),
      (∀ i, I4Contacto.Absolute σ (σ (3 / 2)) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (I4Base.Operators.classRank B : Cardinal) ∧
      RingHom.ker (MvPolynomial.aeval y :
          MvPolynomial I K →ₐ[K] evaluationField (.inr w : Place ℚ)).toRingHom =
        Ideal.span (Thin.Final.idealForms B (3 / 2)) := by
  have read (u : FinitePlace ℚ) (s : K →+* evaluationField (.inr u : Place ℚ)) :
      ‖s (3 / 2)‖ = u 3 / u 2 := by
    have h (n : ℕ) : ‖s (n : K)‖ = u (n : ℚ) := by
      rw [map_natCast]
      exact LocalFields.norm_natCast u n
    have h2 := h 2
    have h3 := h 3
    push_cast at h2 h3
    rw [map_div₀, norm_div, h2, h3]
  have nat_le (u : FinitePlace ℚ) (n : ℕ) : u (n : ℚ) ≤ 1 := LocalFields.natCast_le_one u n
  have contracts (u : Place ℚ) (s : K →+* evaluationField u) (lt : ‖s (3 / 2)‖ < 1) : u = .inr w := by
    cases u with
    | inl u =>
      exfalso
      have e : s (3 / 2) = (3 / 2 : ℂ) := by
        rw [map_div₀, map_ofNat, map_ofNat]
        rfl
      have n : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      have lt' : ‖(3 / 2 : ℂ)‖ < 1 := e ▸ lt
      rw [n] at lt'
      norm_num at lt'
    | inr u =>
      rw [read u s] at lt
      have two : 0 < u 2 := FinitePlace.pos_iff.mpr two_ne_zero
      have small : u 3 < 1 := by
        rw [div_lt_one two] at lt
        exact lt.trans_le (by exact_mod_cast nat_le u 2)
      exact congrArg Sum.inr (place_eq Nat.prime_three u w (by exact_mod_cast small)
        (by exact_mod_cast h3))
  have lt : ‖σ (3 / 2)‖ < 1 := by
    rw [read w σ]
    have two : w 2 = 1 := by
      refine le_antisymm (by exact_mod_cast nat_le w 2) (not_lt.mp fun h2 => ?_)
      have sum : w (1 : ℚ) < 1 := by
        have e : (1 : ℚ) = 3 + -2 := by norm_num
        rw [e]
        refine (map_add_le_max w _ _).trans_lt (max_lt h3 ?_)
        rwa [map_neg_eq_map]
      rw [map_one] at sum
      exact lt_irrefl _ sum
    rw [two, div_one]
    exact h3
  refine singleorbit_transfer (3 / 2) (by norm_num)
    (fun u u' s s' hu hu' => (contracts u s hu).trans (contracts u' s' hu').symm) ?_ _ σ lt S hS L I B reg
  intro u s s' _ _
  refine ⟨RingHom.id _, continuous_id, 1, ⟨1, one_pos, one_pow 1⟩, ?_⟩
  rw [one_mul, RingHom.id_apply]
  simp only [map_div₀, map_ofNat]

end Example
end
end CandidateI.Orbits.SingleOrbit
