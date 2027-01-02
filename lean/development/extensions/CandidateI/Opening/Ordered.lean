import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Opening.PascalPlaces
import CandidateI.SparsePlaceCorollary

/-!
# Ordered factorizations

Article I, Section 1, "Ordered factorizations" (label `orderedfact`): the generating series `G_S` of the numbers of ordered
factorizations into elements of a finite set `S` of primes.

* `opening_ordered`: `G_S(z) = z + ∑_{p ∈ S} G_S(z^p)`, and `G_{2,3}` is the series `G` of formula (1). No external input.
* `ordered_independent`: for distinct nonempty sets the values at a point are algebraically independent, at every contracting
  place. Uses input (b).
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Contacto
open I4Descenso (Place evaluationField)

noncomputable section
namespace CandidateI.Opening

/-! ## Counting ordered factorizations -/

/-- The ordered factorizations of `d` into elements of `S`: the lists of elements of `S` with product `d`. The empty
list is the one factorization of `1` without factors. -/
abbrev Factorizations (S : Finset ℕ) (d : ℕ) := {l : List ℕ // (∀ p ∈ l, p ∈ S) ∧ l.prod = d}

/-- `G_S`: the generating series of the numbers of ordered factorizations into elements of `S`. -/
def orderedSeries (S : Finset ℕ) : Series :=
  PowerSeries.mk fun d => (Nat.card (Factorizations S d) : K)

/-- Separate the first factor. -/
def splitFirst (S : Finset ℕ) (d : ℕ) :
    Factorizations S d ≃ {_u : Unit // d = 1} ⊕
      (Σ p : S, {l : List ℕ // (∀ q ∈ l, q ∈ S) ∧ p.val * l.prod = d}) where
  toFun
    | ⟨[], h⟩ => .inl ⟨(), by simpa using h.2.symm⟩
    | ⟨p :: l, h⟩ => .inr ⟨⟨p, h.1 p (by simp)⟩,
        ⟨l, fun q hq => h.1 q (by simp [hq]), by simpa using h.2⟩⟩
  invFun
    | .inl u => ⟨[], by simp, by simpa using u.2.symm⟩
    | .inr ⟨p, l⟩ => ⟨p.val :: l.1, by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        exacts [p.2, l.2.1 q hq], by simpa using l.2.2⟩
  left_inv := by rintro ⟨_ | ⟨p, l⟩, h⟩ <;> rfl
  right_inv := by rintro (u | ⟨p, l⟩) <;> rfl

variable {S : Finset ℕ}

theorem finite_factorizations (hS : ∀ p ∈ S, p.Prime) (d : ℕ) : Finite (Factorizations S d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · have : IsEmpty (Factorizations S 0) := ⟨fun ⟨l, hl, e⟩ =>
        (hS 0 (hl 0 (List.prod_eq_zero_iff.mp e))).ne_zero rfl⟩
      infer_instance
    have tail (p : S) : Finite {l : List ℕ // (∀ q ∈ l, q ∈ S) ∧ p.val * l.prod = d} := by
      have hp := hS p p.2
      have := ih (d / p) (Nat.div_lt_self pos hp.one_lt)
      refine Finite.of_injective (β := Factorizations S (d / p))
        (fun l => ⟨l.1, l.2.1, (Nat.div_eq_of_eq_mul_right hp.pos l.2.2.symm).symm⟩) ?_
      intro a b e
      exact Subtype.ext (congrArg (fun x : Factorizations S (d / p) => x.1) e)
    exact Finite.of_equiv _ (splitFirst S d).symm

theorem card_factorizations (hS : ∀ p ∈ S, p.Prime) (d : ℕ) :
    Nat.card (Factorizations S d) = (if d = 1 then 1 else 0) +
      ∑ p : S, if p.val ∣ d then Nat.card (Factorizations S (d / p)) else 0 := by
  have whole := finite_factorizations hS d
  have fin := Finite.of_equiv _ (splitFirst S d)
  have tail (p : S) : Finite {l : List ℕ // (∀ q ∈ l, q ∈ S) ∧ p.val * l.prod = d} :=
    Finite.of_injective (fun l => (Sum.inr ⟨p, l⟩ : {_u : Unit // d = 1} ⊕
      (Σ p : S, {l : List ℕ // (∀ q ∈ l, q ∈ S) ∧ p.val * l.prod = d}))) fun a b e => by
        simpa using e
  rw [Nat.card_congr (splitFirst S d), Nat.card_sum, Nat.card_sigma]
  congr 1
  · split_ifs with h
    · simp [h]
    · have : IsEmpty {_u : Unit // d = 1} := ⟨fun u => h u.2⟩
      exact Nat.card_of_isEmpty
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hp := hS p p.2
    split_ifs with h
    · refine Nat.card_congr (Equiv.subtypeEquivRight fun l => and_congr_right fun _ => ?_)
      obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨fun e => Nat.eq_of_mul_eq_mul_left hp.pos e, fun e => by rw [e]⟩
    · have : IsEmpty {l : List ℕ // (∀ q ∈ l, q ∈ S) ∧ p.val * l.prod = d} :=
        ⟨fun l => h ⟨_, l.2.2.symm⟩⟩
      exact Nat.card_of_isEmpty

theorem orderedSeries_zero (hS : ∀ p ∈ S, p.Prime) :
    PowerSeries.constantCoeff (orderedSeries S) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, orderedSeries, PowerSeries.coeff_mk]
  have : IsEmpty (Factorizations S 0) := ⟨fun ⟨l, hl, e⟩ =>
    (hS 0 (hl 0 (List.prod_eq_zero_iff.mp e))).ne_zero rfl⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]

theorem orderedSeries_eq (hS : ∀ p ∈ S, p.Prime) :
    orderedSeries S = PowerSeries.X + ∑ p ∈ S, V p (orderedSeries S) := by
  ext1 d
  rw [map_add, map_sum, PowerSeries.coeff_X, ← Finset.sum_coe_sort S]
  simp only [coeff_V]
  simp only [orderedSeries, PowerSeries.coeff_mk]
  rw [card_factorizations hS d]
  push_cast
  rfl

/-- **Article I, Section 1, "Ordered factorizations"** (label `orderedfact`). For a finite nonempty set `S` of primes let
`G_S` be the generating series of the numbers of ordered factorizations into primes of `S`. Then
`G_S(z) = z + ∑_{p ∈ S} G_S(z^p)` and `G_S(0) = 0`; the coefficients vanish outside `M_S`; and `G_{{2,3}}` is the series
`G` of formula (1). Uses: none. Difference: `S` may be empty. The first clause says that the counted sets are finite. -/
theorem opening_ordered (hS : ∀ p ∈ S, p.Prime) :
    (∀ d, Finite (Factorizations S d)) ∧
    (∀ d, PowerSeries.coeff d (orderedSeries S) = (Nat.card (Factorizations S d) : K)) ∧
    (∀ d, d ∉ Nat.factoredNumbers S → PowerSeries.coeff d (orderedSeries S) = 0) ∧
    orderedSeries S = PowerSeries.X + ∑ p ∈ S, V p (orderedSeries S) ∧
    PowerSeries.constantCoeff (orderedSeries S) = 0 ∧
    ∀ G : Series, PowerSeries.constantCoeff G = 0 → G - V 2 G - V 3 G = PowerSeries.X →
      orderedSeries {2, 3} = G := by
  refine ⟨finite_factorizations hS, fun d => PowerSeries.coeff_mk _ _, fun d hd => ?_,
    orderedSeries_eq hS, orderedSeries_zero hS, fun G zero eq => ?_⟩
  · rw [orderedSeries, PowerSeries.coeff_mk]
    have : IsEmpty (Factorizations S d) := by
      refine ⟨fun ⟨l, hl, e⟩ => hd ?_⟩
      rw [Nat.mem_factoredNumbers]
      have ne : l.prod ≠ 0 := fun h => (hS 0 (hl 0 (List.prod_eq_zero_iff.mp h))).ne_zero rfl
      rw [← e]
      refine ⟨ne, fun p hp => ?_⟩
      have pp := Nat.prime_of_mem_primeFactorsList hp
      obtain ⟨q, hq, pq⟩ := (Prime.dvd_prod_iff pp.prime).mp (Nat.dvd_of_mem_primeFactorsList hp)
      rw [(Nat.prime_dvd_prime_iff_eq pp (hS q (hl q hq))).mp pq]
      exact hl q hq
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · have two : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.mp hp]
        exact Nat.prime_three
    have h := orderedSeries_eq two
    rw [Finset.sum_pair (by norm_num)] at h
    have P : Pascal (orderedSeries {2, 3}) := by
      refine ⟨orderedSeries_zero two, ?_⟩
      nth_rewrite 1 [h]
      ring
    rw [pascalUnique P, pascalUnique ⟨zero, eq⟩]

/-! ## Independence of the values for distinct sets -/

variable {I : Type} [Fintype I]

open I4Base in
/-- The symbols of `G_{S_i}`, over the union of the sets. -/
theorem ordered_symbols {T : Alphabet} (hT : PrimeSet T) (S : I → Finset ℕ) (sub : ∀ i, S i ⊆ T)
    (ne : ∀ i, (S i).Nonempty) (inj : Function.Injective S) :
    ∃ B : I → RowRing T, (∀ i, RegularOperator T (B i)) ∧ IndependentSymbols B ∧
      ∀ i, orderedSeries (S i) = operateRow hT (B i) PowerSeries.X := by
  classical
  let U (i : I) : Finset T := (S i).subtype (· ∈ T)
  have mem (i : I) (p : T) : p ∈ U i ↔ p.val ∈ S i := Finset.mem_subtype
  have Une (i : I) : (U i).Nonempty := by
    obtain ⟨p, hp⟩ := ne i
    exact ⟨⟨p, sub i hp⟩, (mem i _).mpr hp⟩
  have Uinj : Function.Injective U := by
    intro i j e
    refine inj (Finset.ext fun p => ⟨fun h => ?_, fun h => ?_⟩)
    · exact (mem j ⟨p, sub i h⟩).mp (e ▸ (mem i ⟨p, sub i h⟩).mpr h)
    · exact (mem i ⟨p, sub j h⟩).mp (e.symm ▸ (mem j ⟨p, sub j h⟩).mpr h)
  have on (i : I) : PascalOn (U i) (orderedSeries (S i)) := by
    have hS : ∀ p ∈ S i, p.Prime := fun p hp => hT p (sub i hp)
    refine ⟨orderedSeries_zero hS, ?_⟩
    have s := Finset.sum_subtype_of_mem (p := (· ∈ T)) (s := S i)
      (fun p => V p (orderedSeries (S i))) (sub i)
    exact (orderedSeries_eq hS).trans (congrArg (PowerSeries.X + ·) s.symm)
  have unit (i : I) : IsUnit ((den T (weights (U i) 0) : MvPolynomial T K) : RowRing T) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, I4Base.origin]
    exact isUnit_one
  choose B hB using fun i => (unit i).exists_right_inv
  have nz (i : I) : weights (U i) 0 ≠ 0 := by
    obtain ⟨p, hp⟩ := Une i
    intro h
    exact (weight_ne hT 0).mpr hp (congrFun h p)
  refine ⟨B, fun i => ⟨1, _, I4Base.origin _, by rw [hB i, MvPolynomial.coe_one]⟩,
    inverses nz (fun i j e => Uinj (weight_eq hT (Une i) e).1) B hB, fun i => ?_⟩
  exact (operateRow_from_inverse hT _ (B i) (by rw [mul_comm]; exact hB i) (on i).1
    (eulerEquation hT (on i) 0).2).symm

/-- **Article I, Section 1, "Ordered factorizations"** (label `orderedfact`), second assertion. For distinct nonempty finite
prime sets `S_1, …, S_t`, every algebraic `α ≠ 0` and every contracting place, the values `G_{S_i}(α)` are algebraically
independent. Uses: input (b) (Theorem A(3) at a contracting place).
Difference: the place may belong to any number field. The sentence of the text on the limiting support for
`|S_i| ≥ 3` is `ordered_limiting` in `CandidateI/Opening/Grid.lean`. -/
theorem ordered_independent [ExternalInput.Logarithms] (S : I → Finset ℕ) (prime : ∀ i, ∀ p ∈ S i, p.Prime)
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
  have h := CandidateI.SparsePlace.thirdAtPlace hT sol v φ nz lt
  exact ⟨_, h.1, independent_of_classes h.2.1 li⟩

end CandidateI.Opening
end
