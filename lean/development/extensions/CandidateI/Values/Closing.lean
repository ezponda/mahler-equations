import CandidateI.Values.Contracting
import CandidateI.Values.DensityConstant
import trust.CutLib

/-!
# Article I: the density of the strict covers, and the two contracting places of `2/3`

* `strict_cover_density`: Section 6, "How much density is sufficient", for the construction of Theorem 6.3, without a
  hypothesis on the input. The same statement with input (a) as a hypothesis is `strict_cover_scales` in
  `CandidateI.Values.DensityInputs`.
* `twoThirds_not_exchanged`: the last clause after Corollary 17.3, "For `2/3` the real and `2`-adic places contract and
  cannot be exchanged by these operations."

The operations of Corollary 17.3 are a continuous local Galois automorphism `τ` of a completed algebraic closure `ℂ_v`,
followed by multiplication by a root of unity. They act inside one `ℂ_v`. To exchange the two places one would need a
continuous homomorphism from one of the two completed algebraic closures to the other, and there is none. Without
continuity the argument fails, since `ℂ` and `ℂ_2` are isomorphic as abstract fields (a remark, not formalized).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Effective NumberField I4Descenso Filter
open scoped Classical Topology

namespace CandidateI.Values
noncomputable section

/-! ### The strict covers -/

/-- **Section 6, "a positive constant independent of `d, J`"**, for the construction of Theorem 6.3: under its hypotheses
(shifts) holds at arbitrarily large scales with the density `(1 + 2·3^k)⁻¹`, `k` the number of regions, for all `d, J`.
Uses: input (a), proved from the imported subspace theorem. Difference: none. -/
theorem strict_cover_density {S : Alphabet} {L : Labels} {I : Type} [Fintype I] (hS : PrimeSet S)
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (cnd : ∀ l : L, ∀ h : ArticleI.Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, PairconesPrinted.PrintedLimit (FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p) :
    0 < density (3 ^ Fintype.card ι) ∧
      ∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J (density (3 ^ Fintype.card ι)) :=
  ⟨by unfold density; positivity, fun d J => largeScales_of_printed
    (ShiftsPrinted.shifts_printed (f := fun i => I4Base.Operators.action hS (B i)) hS B reg (fun _ => rfl) cnd
      pb le strict cov d J)⟩

/-! ### The two places of `2/3` -/

/-- A rational number has in the completed algebraic closure at `v` the absolute value of `v`. -/
theorem norm_ratCast_place (v : Place ℚ) (q : ℚ) : ‖(q : evaluationField v)‖ = mag v q := by
  obtain ⟨σ, -⟩ := evaluationEmbedding v (algebraMap ℚ K)
  have h := norm_image v σ q
  rwa [map_ratCast] at h

/-- A continuous homomorphism between two completed algebraic closures maps small rational numbers to small ones. -/
theorem small_of_continuous {v v' : Place ℚ} (τ : evaluationField v →+* evaluationField v') (cont : Continuous τ)
    (q : ℚ) (h : mag v q < 1) : mag v' q < 1 := by
  have t : Tendsto (fun n : ℕ => (q : evaluationField v) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_ratCast_place]; exact h)
  have t' := ((cont.tendsto 0).comp t).norm
  rw [map_zero, norm_zero] at t'
  have e : (fun n : ℕ => ‖(τ ∘ fun n : ℕ => (q : evaluationField v) ^ n) n‖) = fun n => mag v' q ^ n := by
    funext n
    rw [Function.comp_apply, map_pow, map_ratCast, norm_pow, norm_ratCast_place]
  rw [e] at t'
  exact (le_abs_self _).trans_lt (tendsto_pow_atTop_nhds_zero_iff.mp t')

/-- Two different contracting places of `2/3` are told apart by a rational number: by `1/3` and by `2`. -/
theorem twoThirds_separated {v v' : Place ℚ} (hv : mag v (2 / 3) < 1) (hv' : mag v' (2 / 3) < 1) (ne : v ≠ v') :
    ∃ q : ℚ, mag v q < 1 ∧ ¬ mag v' q < 1 := by
  rcases (twoThirds_contracts v).mp hv with ⟨r, rfl⟩ | ⟨w, rfl, h2⟩ <;>
    rcases (twoThirds_contracts v').mp hv' with ⟨r', rfl⟩ | ⟨w', rfl, h2'⟩
  · exact absurd (congrArg Sum.inl (infinite_eq r r')) ne
  · refine ⟨1 / 3, ?_, ?_⟩
    · change r (1 / 3) < 1
      rw [infinite_apply]
      norm_num [abs_of_pos]
    · change ¬ w' (1 / 3) < 1
      have h3 := eq_one_of_coprime w' (m := 2) (n := 3) (by norm_num) (by exact_mod_cast h2')
      push_cast at h3
      rw [map_div₀, map_one, h3]
      norm_num
  · refine ⟨2, h2, ?_⟩
    change ¬ r' 2 < 1
    rw [infinite_apply]
    norm_num
  · obtain ⟨u, -, uniq⟩ := exists_unique_place Nat.prime_two
    exact absurd (congrArg Sum.inr ((uniq w (by exact_mod_cast h2)).trans (uniq w' (by exact_mod_cast h2')).symm)) ne

/-- **"For `2/3` the real and `2`-adic places […] cannot be exchanged by these operations"** (after Corollary 17.3). Let
`v ≠ v'` be contracting places of `2/3`; by `twoThirds_contracts` they are the real place and the `2`-adic place, in
either order.
* There is no continuous ring homomorphism from the completed algebraic closure at `v` to the one at `v'`. In particular
  no contracting image `y'` at `v'` is `ζ τ(y)` with `y` a contracting image at `v`, `τ` continuous and `ζ` a root of
  unity.
* No endomorphism `ρ` of `K` carries one absolute value to the other: for all embeddings `σ`, `σ'` of `K` at `v`, `v'`,
  the absolute values `|σ(x)|` and `|σ'(ρ(x))|` of `K` are not equivalent.
Uses: none. Difference: stronger, the printed operations are automorphisms of one completed algebraic closure. -/
theorem twoThirds_not_exchanged {v v' : Place ℚ} (hv : mag v (2 / 3) < 1) (hv' : mag v' (2 / 3) < 1)
    (ne : v ≠ v') :
    (∀ τ : evaluationField v →+* evaluationField v', ¬ Continuous τ) ∧
      ∀ (σ : K →+* evaluationField v) (σ' : K →+* evaluationField v') (ρ : K →+* K),
        ¬ ((NormedField.toAbsoluteValue (evaluationField v)).comp σ.injective).IsEquiv
          ((NormedField.toAbsoluteValue (evaluationField v')).comp (σ'.comp ρ).injective) := by
  obtain ⟨q, small, large⟩ := twoThirds_separated hv hv' ne
  refine ⟨fun τ cont => large (small_of_continuous τ cont q small), fun σ σ' ρ e => large ?_⟩
  have h := (e.lt_one_iff (x := (q : K))).mp (by
    change ‖σ (q : K)‖ < 1
    rw [norm_image]
    exact small)
  change ‖σ' (ρ (q : K))‖ < 1 at h
  rwa [map_ratCast, norm_image] at h

end
end CandidateI.Values

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateI.Values.twoThirds_not_exchanged]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"The places of 2/3: closure free of the provider and of Matveev (union {size})"
