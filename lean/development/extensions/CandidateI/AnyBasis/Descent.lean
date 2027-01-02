import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.AnyBasis.Generated
import CandidateI.Sections.IndependenceOverClosure
import ArticleOne.I4DescensoAllPlaces

/-!
# Theorems 10.1 (`descent`) and 13.4 (`scalarcells`) for every choice of the integral bases

Article I, `band.tex` and `product.tex`. The statements are those of the article, for a list

  `F_i(z) = ∑_{s ∈ M_S} c_i(s) Θ_i(z^s)`

with one seed `Θ_i` of a given type for each `i` and rational weights `c_i(s)`.

* `IntegralBasis m`: a basis with integer entries of the span of the primitive characters of conductor `m`. `Bases` is one such
  basis for each conductor, in any way. Every conductor has one (`nonempty_integralBasis`).
* `Regular`, `coefficient`: a regular type (conductor, vector of its basis, order) and the coefficients of its seed. The type `ι` is
  `none`, with the seed `z`.
* `Data`: the types and the weights; `series` is the list `F_i`, `value` its values at a place, `Bounded` the condition on the weights, and
  `Spans T U` the band condition on `T ≤ log s ≤ U`.
* `band_independence`, `band_measure`: Theorem 10.1. `band_independence_algebraic`: the independence over the field of all algebraic numbers, as printed.
  `band_measure_displayed`: the value of `C_D` displayed after the theorem.
* `summable_series`: the values are sums of absolutely convergent series. `summable_series_complex`: the same in a complex embedding.
* `single_series`, `single_series_pisot_salem`: Theorem 13.4. Its last display, on `∑ ω(s)/(b^s - 1)`, is `I4Descenso.Lambert.intBase`.

Differences: in `band_independence` the independence is over the number field `E` that contains `α`. At a finite place the norm is that of Mathlib, which
is the absolute value of the article to the power `[E_v : ℚ_p]`, so a lower bound for it implies the printed one. `S` contains the primes of the conductors, as the
article asks; it need not have two elements. The exponent in `band_measure_displayed` is that of an alphabet `S' ⊇ S` with at least
two primes, `S' = S` when `S` has two.

The proofs reduce the statements to the declarations of `CandidateI.AnyBasis.Generated`.
-/

set_option autoImplicit false

open ArticleI Finset Filter Real NumberField
open I4Descenso (Place mag completion completionEmbedding logBand)
open scoped Classical

namespace CandidateI.AnyBasis
noncomputable section

/-- An integral basis for the conductor `m`: vectors with integer entries, indexed by the units modulo `m`, which form a basis over the algebraic
numbers of the span of the primitive characters of conductor `m`. -/
structure IntegralBasis (m : ℕ) [NeZero m] where
  index : Type
  finite : Fintype index
  vector : index → (ZMod m)ˣ → ℤ
  independent : LinearIndependent K fun (i : index) (u : (ZMod m)ˣ) => (vector i u : K)
  span_eq : Submodule.span K (Set.range fun (i : index) (u : (ZMod m)ˣ) => (vector i u : K)) =
    Submodule.span K {g | ∃ χ : DirichletCharacter K m, χ.IsPrimitive ∧ g = fun u : (ZMod m)ˣ => χ u}

/-- Every conductor has an integral basis, so the theorems of this file are about existing objects. -/
theorem nonempty_integralBasis (m : ℕ) [NeZero m] : Nonempty (IntegralBasis m) := by
  obtain ⟨index, finite, v, independent, integral, span⟩ := integralBasis m
  choose vector h using fun i => (integral i).2
  have e : (fun (i : index) (u : (ZMod m)ˣ) => (vector i u : K)) = v := funext fun i => funext fun u => (h i u).symm
  exact ⟨⟨index, finite, vector, e ▸ independent, by rw [e]; exact span⟩⟩

/-- One integral basis for each conductor. -/
abbrev Bases := ∀ (m : ℕ) [NeZero m], IntegralBasis m

/-- A regular type: a conductor, a vector of its basis and an order. -/
structure Regular (bases : Bases) where
  conductor : ℕ
  [nonzero : NeZero conductor]
  index : (bases conductor).index
  order : ℕ

attribute [instance] Regular.nonzero

variable {bases : Bases} {S : Alphabet} {I : Type}

/-- The coefficient of `z^n` in the seed `Θ`. For `ι` (`none`) the seed is `z`. For a regular type of conductor `f`, vector `ψ` and
order `k` it is `∑ n^k ψ(n) z^n`, over the `n ≥ 1` prime to `f`. -/
def coefficient : Option (Regular bases) → ℕ → ℚ
  | none, n => if n = 1 then 1 else 0
  | some a, n => if h : n ≠ 0 ∧ IsUnit (n : ZMod a.conductor) then
      (n : ℚ) ^ a.order * ((bases a.conductor).vector a.index h.2.unit : ℚ) else 0

/-- The data of Theorems 10.1 and 13.4: for each `i`, a type and rational weights `c_i(s)`. The primes of the conductors are in `S`. -/
structure Data (bases : Bases) (S : Alphabet) (I : Type) where
  type : I → Option (Regular bases)
  weight : I → ℕ → ℚ
  conductor_mem : ∀ i a, type i = some a → a.conductor.primeFactors ⊆ S

namespace Data

/-- The series `F_i(z) = ∑_{s ∈ M_S} c_i(s) Θ_i(z^s)`. -/
def series (A : Data bases S I) (i : I) : PowerSeries ℚ := PowerSeries.mk fun n =>
  ∑ s ∈ n.divisors with s.primeFactors ⊆ S, A.weight i s * coefficient (A.type i) (n / s)

/-- The value of `F_i` at `α` in the completion at the place `v`. -/
def value {E : Type} [Field E] [NumberField E] (A : Data bases S I) (α : E) (v : Place E) (i : I) : completion E v :=
  ∑' n, ((PowerSeries.coeff n (A.series i) : ℚ) : completion E v) * completionEmbedding v α ^ n

/-- For `s ≤ X` the absolute values of the weights and a common denominator are at most `(X + 2)^p`. -/
def Bounded (A : Data bases S I) (p : ℕ) : Prop :=
  ∀ X : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ (X + 2) ^ p ∧ ∀ i s, 0 < s → s ≤ X → s.primeFactors ⊆ S →
    |A.weight i s| ≤ ((X + 2) ^ p : ℕ) ∧ ∃ z : ℤ, (z : ℚ) = d * A.weight i s

/-- The band condition: for each type of the list, with index set `I_θ`, the rows `(c_i(s))_{i ∈ I_θ}`, for `s ∈ M_S` and `T ≤ log s ≤ U`,
span `ℚ^{I_θ}`. -/
def Spans (A : Data bases S I) (T U : ℝ) : Prop :=
  ∀ θ ∈ Set.range A.type, Submodule.span ℚ
    {row : {i // A.type i = θ} → ℚ | ∃ s : ℕ, 0 < s ∧ s.primeFactors ⊆ S ∧ T ≤ log s ∧ log s ≤ U ∧
      row = fun i => A.weight i.val s} = ⊤

end Data

/-! ### The same data in the form of the generated declarations -/

/-- The bases, with the properties that the proofs use. -/
def seedBasis (bases : Bases) (m : ℕ) [NeZero m] : SeedBasis m where
  I := (bases m).index
  finite := (bases m).finite
  v i u := ((bases m).vector i u : K)
  integral i := by
    refine ⟨?_, fun u => ⟨(bases m).vector i u, rfl⟩⟩
    rw [← primitiveFibreSpace]
    exact (bases m).span_eq ▸ Submodule.subset_span (Set.mem_range_self i)
  good k := by
    set v : (bases m).index → (ZMod m)ˣ → K := fun i u => ((bases m).vector i u : K)
    have spans : Submodule.span K (Set.range v) = Submodule.span K (primitiveColumns m) := (bases m).span_eq
    have e : Submodule.span K (Set.range (periodicSeed m k ∘ v)) =
        Submodule.span K {g | ∃ χ : DirichletCharacter K m, χ.IsPrimitive ∧ g = weighted χ k} := by
      rw [Set.range_comp, ← Submodule.map_span, spans, Submodule.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨u, ⟨χ, h, rfl⟩, rfl⟩
        exact ⟨χ, h, periodicCharacter χ k⟩
      rintro ⟨χ, h, rfl⟩
      exact ⟨_, ⟨χ, h, rfl⟩, periodicCharacter χ k⟩
    refine ⟨(bases m).independent.map' _ (LinearMap.ker_eq_bot.mpr (periodicInj k)), fun i => ⟨?_, fun n => ?_⟩, e⟩
    · apply seedSpaceAllowed
      have sub : Submodule.span K (Set.range (periodicSeed m k ∘ v)) ≤ seedSpace := by
        rw [e]
        apply Submodule.span_le.mpr
        rintro _ ⟨χ, _, rfl⟩
        exact weightedMem χ k
      exact sub (Submodule.subset_span (Set.mem_range_self i))
    rw [periodicCoeff, zeroExtension]
    split
    · exact ⟨0, by simp⟩
    split
    next h => exact ⟨(n : ℤ) ^ k * (bases m).vector i h.unit, by simp⟩
    exact ⟨0, by simp⟩

/-- A regular type as a generated one. -/
def toSeed (a : Regular bases) : Generated.I4Descenso.BasisSeed (seedBasis bases) :=
  Generated.I4Descenso.BasisSeed.mk (seedBasis bases) a.conductor a.index a.order

theorem toSeed_injective : Function.Injective (toSeed (bases := bases)) := by
  let back (b : Generated.I4Descenso.BasisSeed (seedBasis bases)) : Regular bases :=
    { conductor := Generated.I4Descenso.BasisSeed.g (seedBasis bases) b
      nonzero := Generated.I4Descenso.BasisSeed.nz (seedBasis bases) b
      index := Generated.I4Descenso.BasisSeed.i (seedBasis bases) b
      order := Generated.I4Descenso.BasisSeed.k (seedBasis bases) b }
  exact Function.LeftInverse.injective (g := back) fun _ => rfl

theorem toSeed_option {θ η : Option (Regular bases)} : θ.map toSeed = η.map toSeed ↔ θ = η :=
  (Option.map_injective toSeed_injective).eq_iff

namespace Data

/-- The data in the form of the generated declarations. -/
def generated (A : Data bases S I) : Generated.I4Descenso.Data (seedBasis bases) S I :=
  Generated.I4Descenso.Data.mk (seedBasis bases) (fun i => (A.type i).map toSeed) A.weight (by
    intro i
    cases h : A.type i with
    | none => exact (Nat.primeFactors_zero ▸ Finset.empty_subset S :)
    | some a => exact A.conductor_mem i a h)

/-- The columns of the generated data. -/
def columns (A : Data bases S I) : I4Descenso.Columns S I :=
  Generated.I4Descenso.Data.columns (seedBasis bases) A.generated

theorem entry (a : Regular bases) (t : ZMod a.conductor) :
    Generated.I4Descenso.BasisSeed.entry (seedBasis bases) (toSeed a) t =
      if h : IsUnit t then ((bases a.conductor).vector a.index h.unit : ℚ) else 0 := by
  have e := Generated.I4Descenso.BasisSeed.cast (seedBasis bases) (toSeed a) t
  have e' : ((Generated.I4Descenso.BasisSeed.entry (seedBasis bases) (toSeed a) t : ℚ) : ℂ) =
      embed (zeroExtension (fun u => ((bases a.conductor).vector a.index u : K)) t) := e
  have g : ((if h : IsUnit t then ((bases a.conductor).vector a.index h.unit : ℚ) else 0 : ℚ) : ℂ) =
      embed (zeroExtension (fun u => ((bases a.conductor).vector a.index u : K)) t) := by
    unfold zeroExtension
    split <;> simp
  exact_mod_cast e'.trans g.symm

theorem coeff_inputSeed (A : Data bases S I) (i : I) {n s : ℕ} (hn : n ≠ 0) (hs : s ∣ n) :
    PowerSeries.coeff n (I4Descenso.Mesh.inputSeed A.columns i s) = A.weight i s * coefficient (A.type i) (n / s) := by
  have hs0 : s ≠ 0 := fun h => hn (by simpa [h] using hs)
  have q0 : n / s ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hs) (Nat.pos_of_ne_zero hs0)).ne'
  cases h : A.type i with
  | none =>
    have f0 : A.columns.f i = 0 := by
      change Option.elim (Option.map toSeed (A.type i)) _ _ = _
      rw [h]; rfl
    have psi : A.columns.psi i s 1 = A.weight i s * 1 := by
      change A.weight i s * Option.elim (Option.map toSeed (A.type i)) _ _ = _
      rw [h]; rfl
    have one : n = s ↔ n / s = 1 :=
      ⟨fun e => by rw [e, Nat.div_self (Nat.pos_of_ne_zero hs0)], fun e => by
        rw [← Nat.div_mul_cancel hs, e, one_mul]⟩
    rw [I4Descenso.Mesh.inputSeed, ite_eq_left f0, PowerSeries.coeff_monomial, psi]
    simp only [coefficient, one]
    split <;> simp
  | some a =>
    have f0 : A.columns.f i = a.conductor := by
      change Option.elim (Option.map toSeed (A.type i)) _ _ = _
      rw [h]; rfl
    have ord : A.columns.order i = a.order := by
      change Option.elim (Option.map toSeed (A.type i)) _ _ = _
      rw [h]; rfl
    have psi (t : ℕ) : A.columns.psi i s t = A.weight i s *
        if h : IsUnit (t : ZMod a.conductor) then ((bases a.conductor).vector a.index h.unit : ℚ) else 0 := by
      rw [← entry]
      change A.weight i s * Option.elim (Option.map toSeed (A.type i)) _ _ = _
      rw [h]; rfl
    rw [I4Descenso.Mesh.inputSeed, ite_eq_right (by rw [f0]; exact NeZero.ne _), I4Descenso.periodic, PowerSeries.coeff_mk, ite_eq_left hs,
      ite_eq_right q0, psi, ord]
    simp only [coefficient, q0, ne_eq, not_false_eq_true, true_and]
    split <;> ring

/-- The two descriptions give the same series. -/
theorem series_eq (A : Data bases S I) : A.series = I4Descenso.Mesh.input A.columns := by
  funext i
  ext n
  simp only [series, I4Descenso.Mesh.input, PowerSeries.coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.divisors_zero, Finset.filter_empty, Finset.sum_empty]
    refine (Finset.sum_eq_zero fun s h => ?_).symm
    obtain ⟨m, h0, -⟩ := BridgeDescent.mem_allowed.mp h
    rw [Finset.mem_range] at m
    omega
  have sub : (n.divisors.filter fun s => s.primeFactors ⊆ S) ⊆ I4Descenso.Plan.allowed S n := by
    intro s h
    rw [Finset.mem_filter, Nat.mem_divisors] at h
    rw [BridgeDescent.mem_allowed, Finset.mem_range]
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.1.1
    exact ⟨by omega, Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero hn), h.2⟩
  rw [← Finset.sum_subset sub]
  · refine Finset.sum_congr rfl fun s h => ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at h
    exact (A.coeff_inputSeed i hn h.1.1).symm
  · intro s hs out
    have nd : ¬ s ∣ n := fun d => out (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨d, hn⟩, (BridgeDescent.mem_allowed.mp hs).2.2⟩)
    rw [I4Descenso.Mesh.inputSeed]
    split
    · rw [PowerSeries.coeff_monomial, ite_eq_right fun e : n = s => nd (e ▸ dvd_rfl)]
    · rw [I4Descenso.periodic, PowerSeries.coeff_mk, ite_eq_right nd]

theorem value_eq {E : Type} [Field E] [NumberField E] (A : Data bases S I) (α : E) (v : Place E) :
    A.value α v = I4Descenso.completedValue (I4Descenso.Mesh.input A.columns) α v := by
  rw [← series_eq]; rfl

theorem Bounded.generated {A : Data bases S I} {p : ℕ} (h : A.Bounded p) :
    Generated.I4Descenso.Data.WeightBound (seedBasis bases) A.generated p := by
  intro X
  obtain ⟨d, pos, le, k⟩ := h X
  refine ⟨d, pos, le, fun i s hs => ?_⟩
  obtain ⟨m, h0, hS⟩ := BridgeDescent.mem_allowed.mp hs
  exact k i s h0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp m)) hS

theorem span_congr {P Q : I → Prop} (h : P = Q) (w : I → ℕ → ℚ) (B : Set ℕ)
    (k : Submodule.span ℚ ((fun s (i : {i // P i}) => w i.val s) '' B) = ⊤) :
    Submodule.span ℚ ((fun s (i : {i // Q i}) => w i.val s) '' B) = ⊤ := by
  subst h; exact k

theorem Spans.generated {A : Data bases S I} {T U : ℝ} (h : A.Spans T U) :
    Generated.I4Descenso.Data.bandRank (seedBasis bases) A.generated (logBand S T U) := by
  intro i
  have k := h (A.type i) ⟨i, rfl⟩
  refine span_congr (P := fun j => A.type j = A.type i) (funext fun j => propext toSeed_option.symm) A.weight _ ?_
  rw [← k]
  congr 1
  ext row
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, rfl⟩
  · rintro ⟨s, h1, h2, h3, h4, rfl⟩; exact ⟨s, ⟨h1, h2, h3, h4⟩, rfl⟩

end Data

/-! ### Theorem 10.1 -/

variable {E : Type} [Field E] [NumberField E] {α : E}

/-- **The series converge absolutely** at every contracting place (the paragraph before Theorem 10.1). -/
theorem summable_series [Fintype I] (A : Data bases S I) {p : ℕ} (growth : A.Bounded p) (ne : α ≠ 0)
    (v : Place E) (lt : mag v α < 1) (i : I) :
    Summable fun n => ‖((PowerSeries.coeff n (A.series i) : ℚ) : completion E v) * completionEmbedding v α ^ n‖ := by
  have := Generated.CandidateI.BridgeDescent.summable_input (seedBasis bases) A.generated growth.generated ne v lt
    (completionEmbedding v) (I4Descenso.norm_completionEmbedding v) i
  rw [A.series_eq]
  exact this

/-- **Theorem 10.1 (Degree descent under the band condition; label `descent`), independence over the number field `E`**, for every choice of the integral bases.
`α ≠ 0` lies in `E`, and an infinite place `v₀` contracts it. If for all large `T` the rows with `T ≤ log s ≤ T^B` satisfy the band condition, then
the values at `α` are algebraically independent over `E` at some contracting place. `band_independence_algebraic` has the field of the article. Uses input (a). -/
theorem band_independence [ExternalInput.Evertse] [Fintype I] [Nonempty I] (hS : ∀ p ∈ S, p.Prime)
    (A : Data bases S I) {p : ℕ} (growth : A.Bounded p) (ne : α ≠ 0) (v₀ : InfinitePlace E) (lt : v₀ α < 1)
    {B : ℝ} (hB : 1 < B) (band : ∀ᶠ T : ℝ in atTop, A.Spans T (T ^ B)) :
    ∃ v : Place E, mag v α < 1 ∧
      (let _ := (completionEmbedding v).toAlgebra
       AlgebraicIndependent E (A.value α v)) := by
  obtain ⟨v, hv, h⟩ := Generated.CandidateI.BridgeDescent.bandIndependence_any (seedBasis bases) hS A.generated
    growth.generated ne v₀ lt hB (band.mono fun _ h => h.generated)
  refine ⟨v, hv, ?_⟩
  rw [A.value_eq]
  exact h

/-- **Theorem 10.1, independence over the algebraic numbers**, as printed, for every choice of the integral bases. `K` is the field of all algebraic numbers and
`e` embeds `E` in it. At some contracting place `v` the following holds. For every embedding `j` of `E_v` in `evaluationField v` (`ℂ`, or the completion of an
algebraic closure of `E_v`) and every embedding `σ` of `K` that agrees with `E → E_v → evaluationField v` on `E`, the values are algebraically independent over `σ(K)`.
For the standard inclusion `j` such a `σ` exists. At a complex place Mathlib chooses one of two conjugate embeddings of `E`; if the given realization of `K` in `ℂ` extends the
other one, take for `j` the complex conjugation. Uses input (a). -/
theorem band_independence_algebraic [ExternalInput.Evertse] [Fintype I] [Nonempty I] (hS : ∀ p ∈ S, p.Prime)
    (A : Data bases S I) {p : ℕ} (growth : A.Bounded p) (ne : α ≠ 0) (v₀ : InfinitePlace E) (lt : v₀ α < 1)
    {B : ℝ} (hB : 1 < B) (band : ∀ᶠ T : ℝ in atTop, A.Spans T (T ^ B)) (e : E →+* K) :
    ∃ v : Place E, mag v α < 1 ∧
      (∃ σ : K →+* I4Descenso.evaluationField v,
        σ.comp e = (I4Descenso.evaluationInclusion v).comp (completionEmbedding v)) ∧
      ∀ (j : completion E v →+* I4Descenso.evaluationField v) (σ : K →+* I4Descenso.evaluationField v),
        σ.comp e = j.comp (completionEmbedding v) →
          (let _ := σ.toAlgebra
           AlgebraicIndependent K fun i => j (A.value α v i)) := by
  obtain ⟨v, hv, h⟩ := band_independence hS A growth ne v₀ lt hB band
  exact ⟨v, hv, I4Descenso.evaluationEmbedding v e, fun j σ hσ =>
    Sections.independent_over_closure v j σ e hσ.symm h⟩

theorem heightZ_le [Fintype I] {P : MvPolynomial I ℤ} {h : ℝ} (two : log 2 ≤ h) (size : ∀ m, |(P.coeff m : ℝ)| ≤ exp h) :
    I4Descenso.heightZ P ≤ h := by
  rw [I4Descenso.heightZ, Real.log_le_iff_le_exp (by positivity)]
  refine max_le ((Real.log_le_iff_le_exp two_pos).mp two) ?_
  have bound : I4Descenso.sizeZ P ≤ ⌊exp h⌋₊ := Finset.sup_le fun m _ => Nat.le_floor (by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact size m)
  exact (Nat.cast_le.mpr bound).trans (Nat.floor_le (exp_pos h).le)

theorem observed_eq (A : Data bases S I) (P : MvPolynomial I ℤ) (v : Place E) :
    I4Descenso.observed (I4Descenso.Mesh.input A.columns) P α v = ‖MvPolynomial.aeval (A.value α v) P‖ := by
  rw [I4Descenso.observed_eq, ← A.value_eq, I4Descenso.ratPoly]
  congr 1
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

/-- **The exponent displayed after Theorem 10.1**, for every choice of the integral bases, over any set `S' ⊇ S` of at least two primes
(`S' = S` when `S` has two): with `0 < ρ < 1/(100(|S'|+1)(D+1))`, `κ = ρ/(100(|S'|+1)(D+1))` and `η = κ/(8|S'|)`, as in the article,
`C_D = 1 + (2(1+ρ)/η) (4/η)^(D-1)`. The threshold for `h` is not effective. At a finite place the norm is a power, with exponent `≥ 1`, of the absolute value of the
article, so the bound implies the printed one. Uses input (a). -/
theorem band_measure_displayed [ExternalInput.Evertse] [Fintype I] [Nonempty I] {S' : Alphabet} (hS : ∀ p ∈ S', p.Prime)
    (sub : S ⊆ S') (two : 2 ≤ S'.card) {D : ℕ} (hD : 1 ≤ D) {ρ κ η : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / (100 * ((S'.card : ℝ) + 1) * (D + 1))) (hκ : κ = ρ / (100 * ((S'.card : ℝ) + 1) * (D + 1)))
    (hη : η = κ / (8 * S'.card)) (A : Data bases S I) {p : ℕ} (growth : A.Bounded p) (ne : α ≠ 0)
    (v₀ : InfinitePlace E) (lt : v₀ α < 1) {C₀ : ℝ} (hC₀ : 0 < C₀) (band : ∀ᶠ T : ℝ in atTop, A.Spans T (T + C₀)) :
    ∀ᶠ h : ℝ in atTop, ∀ P : MvPolynomial I ℤ, P ≠ 0 → P.totalDegree ≤ D → (∀ m, |(P.coeff m : ℝ)| ≤ exp h) →
      ∃ v : Place E, mag v α < 1 ∧
        exp (-(h ^ (1 + 2 * (1 + ρ) / η * (4 / η) ^ (D - 1)))) ≤ ‖MvPolynomial.aeval (A.value α v) P‖ := by
  have par : I4Descenso.Parameters S'.card D ρ κ (κ / (4 * S'.card)) η := ⟨two, hρ, hρ', hκ, rfl, hη⟩
  have main := Generated.CandidateI.BridgeDescent.shortMeasure_printed (seedBasis bases) hS sub par hD A.generated
    growth.generated ne v₀ lt hC₀ (band.mono fun _ h => h.generated)
  filter_upwards [main, eventually_ge_atTop (log 2)] with h k two' P nz deg size
  obtain ⟨v, hv, low⟩ := k P nz deg (heightZ_le two' size)
  refine ⟨v, hv, ?_⟩
  rw [← observed_eq]
  exact low.le

/-- **Theorem 10.1, measure**, for every choice of the integral bases: if the rows with `T ≤ log s ≤ T + C₀` satisfy the band condition for
all large `T`, then for each `D ≥ 1` there is `C > 0` such that, for every sufficiently large `h`, every nonzero integer polynomial of degree at most `D` and
coefficients at most `exp h` in absolute value has a value of size at least `exp(-h^C)` at some contracting place. The norms are as in `band_measure_displayed`. Uses input (a). -/
theorem band_measure [ExternalInput.Evertse] [Fintype I] [Nonempty I] (hS : ∀ p ∈ S, p.Prime)
    (A : Data bases S I) {p : ℕ} (growth : A.Bounded p) (ne : α ≠ 0) (v₀ : InfinitePlace E) (lt : v₀ α < 1)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (band : ∀ᶠ T : ℝ in atTop, A.Spans T (T + C₀)) {D : ℕ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in atTop, ∀ P : MvPolynomial I ℤ, P ≠ 0 → P.totalDegree ≤ D →
      (∀ m, |(P.coeff m : ℝ)| ≤ exp h) →
        ∃ v : Place E, mag v α < 1 ∧ exp (-(h ^ C)) ≤ ‖MvPolynomial.aeval (A.value α v) P‖ := by
  obtain ⟨hS', many⟩ := I4Descenso.Lambert.alphabetPrimes hS
  obtain ⟨ρ, κ, m, η, par⟩ := I4Descenso.parametersExist (I4Descenso.Lambert.alphabet S).card D many
  have pos := par.bounds.1
  have rp := par.positive
  refine ⟨1 + 2 * (1 + ρ) / η * (4 / η) ^ (D - 1), by positivity, ?_⟩
  exact band_measure_displayed hS' (BridgeDescent.sub_alphabet S) many hD par.positive par.upper par.delta par.width A growth
    ne v₀ lt hC₀ band

/-! ### Theorem 13.4 -/

/-- **Theorem 13.4 (Descent for a single series; label `scalarcells`)**, for every choice of the integral bases: one weight `c_i` for each of finitely many
distinct types, without a band condition, and at least one `c_i` with infinite support. If some place contracts `α ≠ 0`, then `∑ F_i(α)` is transcendental at some
contracting place. Uses input (a). -/
theorem single_series [ExternalInput.Evertse] [Fintype I] (hS : ∀ p ∈ S, p.Prime) (A : Data bases S I) {p : ℕ}
    (growth : A.Bounded p) (distinct : Function.Injective A.type)
    (support : ∃ i, {s : ℕ | 0 < s ∧ s.primeFactors ⊆ S ∧ A.weight i s ≠ 0}.Infinite)
    (ne : α ≠ 0) (contract : ∃ v : Place E, mag v α < 1) :
    ∃ v : Place E, mag v α < 1 ∧ Transcendental ℚ (∑ i, A.value α v i) := by
  obtain ⟨v, hv, h⟩ := Generated.CandidateI.BridgeDescent.scalarcells_any (seedBasis bases) hS A.generated growth.generated
    ((Option.map_injective toSeed_injective).comp distinct) support ne contract
  refine ⟨v, hv, ?_⟩
  rw [A.value_eq]
  exact h

/-- **The series converge absolutely** in a complex embedding `ι` of `E` with `|ι α| < 1`, in particular in Theorem 13.4 under (PS). -/
theorem summable_series_complex [Fintype I] (A : Data bases S I) {p : ℕ} (growth : A.Bounded p) (ne : α ≠ 0)
    (ι : E →+* ℂ) (lt : ‖ι α‖ < 1) (i : I) :
    Summable fun n => ‖((PowerSeries.coeff n (A.series i) : ℚ) : ℂ) * ι α ^ n‖ := by
  have same (a : E) : ‖ι a‖ = mag (.inl (InfinitePlace.mk ι) : Place E) a := (InfinitePlace.apply ι a).symm
  have := Generated.CandidateI.BridgeDescent.summable_input (seedBasis bases) A.generated growth.generated ne
    (.inl (InfinitePlace.mk ι)) (same α ▸ lt) ι same i
  rw [A.series_eq]
  exact this

/-- **Theorem 13.4 under the Pisot-Salem condition (PS) with `e = 1`**, for every choice of the integral bases: the sum is transcendental in the given
complex embedding `ι` of `E = ℚ(α)`. The series converge by `summable_series_complex`. Uses input (a). -/
theorem single_series_pisot_salem [ExternalInput.Evertse] [Fintype I] (hS : ∀ p ∈ S, p.Prime) (A : Data bases S I) {p : ℕ}
    (growth : A.Bounded p) (distinct : Function.Injective A.type)
    (support : ∃ i, {s : ℕ | 0 < s ∧ s.primeFactors ⊆ S ∧ A.weight i s ≠ 0}.Infinite)
    (ι : E →+* ℂ) (mark : I4Descenso.Mark.Condition ι α 1) (generates : IntermediateField.adjoin ℚ {α} = ⊤) :
    Transcendental ℚ (∑ i, ∑' n, ((PowerSeries.coeff n (A.series i) : ℚ) : ℂ) * ι α ^ n) := by
  rw [A.series_eq]
  exact Generated.CandidateI.BridgeDescent.scalarcells_markOne_any (seedBasis bases) hS A.generated growth.generated
    ((Option.map_injective toSeed_injective).comp distinct) support ι mark generates

end
end CandidateI.AnyBasis
