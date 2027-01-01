import ArticleOne.I4ContactoPole
import ArticleOne.I4ContactoDetected
import ArticleOne.I4ContactoSections

/-!
# Principle 5.4 (`polecheck`): reading a rational increment

Article I, Section 5 (`orders.tex`, lines 276 to 311). The development has the existence form for a
rational function without polynomial part (`I4Contacto.poleCheck`). Here the printed statement is
proved for a given finite seed expansion, with the terms of type `ι`.

`R.num /ₘ R.denom` is the polynomial part of `R` at infinity. A seed of label `none` is `ι(z) = z`,
and the coefficient of `X^a` in the entry `A_Θ` is the coefficient of `Θ(z^{s(a)})`,
`s(a) = index S a`.
-/

set_option autoImplicit false

open ArticleI I4Contacto Polynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed

/-- Removing one term from a finite seed expansion leaves an element of the span of the others. -/
theorem without_term {S : Alphabet} {L : Labels} (hS : PrimeSet S) (A : L → MvPolynomial S K)
    (i : L) (a : S →₀ ℕ) :
    expression S L A - (A i).coeff a • V (index S a) (basisSeed i.val) ∈
      avoids (index S a) i.val := by
  by_cases nz : (A i).coeff a = 0
  swap
  · exact spot hS A i a nz
  rw [nz, zero_smul, sub_zero, expression]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [applyOp]
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, indexPos hS b, j.val, ?_, rfl⟩)
  by_contra h
  push Not at h
  have ij : j = i := Subtype.ext h.2
  have ab : b = a := indexInj hS h.1
  rw [ij, ab] at hb
  exact MvPolynomial.mem_support_iff.mp hb nz

/-- A term with coefficient `c` in one expansion and `c'` in another has `c = c'`. -/
theorem same_coefficient {f : Series} {d : ℕ} (hd : 0 < d) (Θ : Option Label) {c c' : K}
    (h : f - c • V d (basisSeed Θ) ∈ avoids d Θ) (h' : f - c' • V d (basisSeed Θ) ∈ avoids d Θ) :
    c = c' := by
  by_contra ne
  have t := (avoids d Θ).sub_mem h' h
  rw [sub_sub_sub_cancel_left, ← sub_smul] at t
  have u := (avoids d Θ).smul_mem (c - c')⁻¹ t
  rw [inv_smul_smul₀ (sub_ne_zero.mpr ne)] at u
  exact primitiveSpot hd Θ u

/-- A polynomial without constant term, less its monomial of degree `d`, avoids the seed `ι` at
dilation `d`. -/
theorem polynomial_term (E : K[X]) (e0 : E.coeff 0 = 0) {d : ℕ} (hd : 0 < d) :
    (E : Series) - E.coeff d • V d (basisSeed none) ∈ avoids d none := by
  have key := polyAvoid (d := d) (E - C (E.coeff d) * X ^ d)
    (by rw [coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right hd.ne, mul_zero, e0, sub_zero]) none
    (Or.inl (by rw [coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, sub_self]))
  have mono : ((C (E.coeff d) * X ^ d : K[X]) : Series) = E.coeff d • V d (basisSeed none) := by
    simp [PowerSeries.smul_eq_C_mul, basisSeed, seedSequence, impulseSeed, Vexpand hd.ne']
  rwa [coe_sub, mono] at key

/-- A rational function with `R(0) = 0` and finite poles only at roots of unity is its polynomial part
at infinity, without the constant term, plus a combination of dilated seeds `Θ ≠ ι` whose dilations
divide orders of poles. -/
theorem pole_expansion {R : RatFunc K} {f : Series} (rep : Represents R f)
    (zero : PowerSeries.constantCoeff f = 0) (reg : R.denom.eval 0 ≠ 0)
    (roots : ∀ ω : K, R.denom.eval ω = 0 → IsOfFinOrder ω) :
    ∃ g ∈ allowed (fun s => ∃ ω : K, R.denom.eval ω = 0 ∧ s ∣ orderOf ω),
      f = g + ((R.num /ₘ R.denom - C ((R.num /ₘ R.denom).coeff 0) : K[X]) : Series) := by
  let D := R.denom
  let Q := R.num /ₘ D
  let q := Q.coeff 0
  let P := R.num %ₘ D + C q * D
  have monic : D.Monic := RatFunc.monic_denom R
  have split : R.num = P + (Q - C q) * D := by
    have := modByMonic_add_div R.num D
    change R.num = R.num %ₘ D + C q * D + (R.num /ₘ D - C q) * D
    linear_combination -this
  have n0 : R.num.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, rep.reduced, map_mul, zero, mul_zero]
  have P0 : P.eval 0 = 0 := by
    have := congrArg (eval 0) split
    rw [n0, eval_add, eval_mul, eval_sub, eval_C, ← coeff_zero_eq_eval_zero Q, sub_self, zero_mul,
      add_zero] at this
    exact this.symm
  have deg : P.natDegree ≤ D.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_le _ _))
    exact natDegree_le_natDegree (degree_modByMonic_le _ monic)
  obtain ⟨g, mem, hg⟩ := decompose (fun s => ∃ ω : K, R.denom.eval ω = 0 ∧ s ∣ orderOf ω) P D reg P0
    deg (fun ω hω => ⟨orderOf ω, (roots ω hω).orderOf_pos, pow_orderOf_eq_one ω,
      fun s hs => ⟨ω, hω, hs⟩⟩)
  refine ⟨g, mem, ?_⟩
  have total := hg.add (polyRep (Q - C q))
  have D0 : emb D ≠ 0 := RatFunc.algebraMap_ne_zero monic.ne_zero
  have same : emb P / emb D + emb (Q - C q) = R := by
    rw [div_add' _ _ _ D0, ← map_mul, ← map_add, ← split]
    exact RatFunc.num_div_denom R
  rw [same] at total
  exact rep.seriesEq total

/-- **Principle 5.4 (`polecheck`).** Let `R(0) = 0` be rational with finite poles only at roots of
unity, and let `(A_Θ)` be a finite seed expansion of `R` over an alphabet `S`. Then:

* each nonzero term of a seed `Θ ≠ ι` with dilation `s` requires a pole of `R` whose order as a root of
  unity is divisible by `s`;
* the terms of type `ι` are exactly the monomials of positive degree of the polynomial part of `R` at
  infinity: the coefficients agree, and every such monomial occurs.

Difference: no condition on the primes of `S` is needed for a given expansion, as in the last sentence
of the printed proof. Uses: none. -/
theorem pole_check {S : Alphabet} {L : Labels} (hS : PrimeSet S) {R : RatFunc K} {f : Series}
    (rep : Represents R f) (zero : PowerSeries.constantCoeff f = 0) (reg : R.denom.eval 0 ≠ 0)
    (roots : ∀ ω : K, R.denom.eval ω = 0 → IsOfFinOrder ω)
    (A : L → MvPolynomial S K) (expansion : f = expression S L A) :
    (∀ (Θ : L) (a : S →₀ ℕ), Θ.val ≠ none → (A Θ).coeff a ≠ 0 →
      ∃ ω : K, R.denom.eval ω = 0 ∧ index S a ∣ orderOf ω) ∧
    (∀ (Θ : L) (a : S →₀ ℕ), Θ.val = none →
      (A Θ).coeff a = (R.num /ₘ R.denom).coeff (index S a)) ∧
    ∀ n : ℕ, 0 < n → (R.num /ₘ R.denom).coeff n ≠ 0 →
      ∃ (Θ : L) (a : S →₀ ℕ), Θ.val = none ∧ index S a = n ∧ (A Θ).coeff a ≠ 0 := by
  obtain ⟨g, mem, eq⟩ := pole_expansion rep zero reg roots
  let E : K[X] := R.num /ₘ R.denom - C ((R.num /ₘ R.denom).coeff 0)
  have e0 : E.coeff 0 = 0 := by
    change (R.num /ₘ R.denom - C ((R.num /ₘ R.denom).coeff 0)).coeff 0 = 0
    rw [coeff_sub, coeff_C_zero, sub_self]
  have en {n : ℕ} (hn : 0 < n) : E.coeff n = (R.num /ₘ R.denom).coeff n := by
    change (R.num /ₘ R.denom - C ((R.num /ₘ R.denom).coeff 0)).coeff n = _
    rw [coeff_sub, coeff_C_of_ne_zero hn.ne', sub_zero]
  -- the terms of type `ι` in `f`
  have iota {n : ℕ} (hn : 0 < n) :
      f - (R.num /ₘ R.denom).coeff n • V n (basisSeed none) ∈ avoids n none := by
    rw [eq, ← en hn, add_sub_assoc]
    refine (avoids n none).add_mem ?_ (polynomial_term E e0 hn)
    refine Submodule.span_mono ?_ mem
    rintro _ ⟨s, hs, Θ, ⟨_, ne⟩, rfl⟩
    exact ⟨s, hs, Θ, Or.inr ne, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Θ a ne nz
    by_contra none'
    have away : f ∈ avoids (index S a) Θ.val := by
      rw [eq]
      refine (avoids _ _).add_mem ?_ (polyAvoid E e0 _ (Or.inr ne))
      refine Submodule.span_mono ?_ mem
      rintro _ ⟨s, hs, Θ', ⟨ok, _⟩, rfl⟩
      refine ⟨s, hs, Θ', Or.inl ?_, rfl⟩
      rintro rfl
      exact none' ok
    refine nz (same_coefficient (indexPos hS a) Θ.val (f := f) (c' := 0) ?_ ?_)
    · rw [expansion]
      exact without_term hS A Θ a
    · rwa [zero_smul, sub_zero]
  · intro Θ a h
    refine same_coefficient (indexPos hS a) Θ.val (f := f) ?_ ?_
    · rw [expansion]
      exact without_term hS A Θ a
    · rw [h]
      exact iota (indexPos hS a)
  · intro n hn nz
    by_contra no
    push Not at no
    refine nz (same_coefficient hn none (f := f) (c' := 0) (iota hn) ?_)
    rw [zero_smul, sub_zero, expansion, expression]
    refine Submodule.sum_mem _ fun Θ _ => ?_
    rw [applyOp]
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, indexPos hS a, Θ.val, ?_, rfl⟩)
    by_contra h
    push Not at h
    exact MvPolynomial.mem_support_iff.mp ha (no Θ a h.2 h.1)

end CandidateI.Printed
