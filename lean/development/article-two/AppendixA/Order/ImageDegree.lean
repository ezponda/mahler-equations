module

/-
Modified copy of `OAI/NumberTheory/Transcendence/PeriodRelations/Groebner/ImageDegree.lean`
from openai/math, revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache License 2.0.
Changes (run 152/158, Mahler project): every `private` removed (23), universe-0 binders
`Type` generalized to `Type*` (four places), outer namespace renamed to `A158.Vendor`.
Removed: `cascade`, `bezout` and the section on `E` (`tower_lo` … `sparse`), which use the
universe-0 predicate `Generated`; imports made public. Proofs of the kept lemmas unchanged.
-/

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Hilbert
public import OAI.NumberTheory.Transcendence.Shared.AffineDimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Degree bounds for sparse elimination

For an irreducible variety of dimension `s` in affine space of dimension
`a`, cut out by equations of degree at most `D ≥ 1`, its degree times `D^s`
is bounded by `D^a`.

The bound follows by successive hypersurface sections. The principal ideal
theorem bounds the dimension from below, and a comparison of Hilbert
functions bounds the dimension and degree from above. A second comparison
controls the degree of a rational image by adjoining the source
coordinates to the image coordinates.
-/

@[expose] public section
noncomputable section

namespace A158.Vendor

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

namespace ImageDegree

open Filter

section
open Polynomial

variable {p q : ℚ[X]}

lemma cut_coeff {D : ℚ}
    (hq : p.natDegree = q.natDegree + 1)
    (he : ∀ᶠ n : ℕ in atTop, q.eval (n : ℚ) ≤ p.eval (n+D) - p.eval (n : ℚ)) :
    projectiveDegree q ≤ projectiveDegree p * D := by
  have h := Growth.compare_coeff (p := q) (q := taylor D p - p) le_rfl (by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub, sub_eq_zero]
    rcases (show p.natDegree ≤ i by omega).eq_or_lt with rfl|hlt
    · exact coeff_taylor_natDegree _ _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]), coeff_eq_zero_of_natDegree_lt hlt])
    (by simpa only [eval_sub, taylor_eval] using he)
  rw [coeff_sub, taylor_coeff,
    eq_X_add_C_of_natDegree_le_one ((natDegree_hasseDeriv_le p q.natDegree).trans (by omega)),
    eval_add, eval_mul, eval_X, eval_C, eval_C, hasseDeriv_coeff, hasseDeriv_coeff, add_comm 1] at h
  simp at h
  rw [projectiveDegree, projectiveDegree, leadingCoeff, leadingCoeff, hq,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

end

open MvPolynomial

variable {σ τ K A B : Type*} [Finite σ] [Finite τ] [Field K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {x : σ → A} {y : τ → B} {p q : Polynomial ℚ} {D : ℕ}

omit [Finite σ] in
lemma map_products (f : A →ₐ[K] B) (n : ℕ) :
    (productsLe K x n).map f.toLinearMap = productsLe K (⇑f ∘ x) n := by
  simp [productsLe, Submodule.map_pow, Submodule.map_span, Set.range_comp, Set.image_insert_eq]

omit [Finite σ] in
lemma hilbert_map_of_injective (f : A →ₐ[K] B) (hf : Function.Injective f) (n : ℕ) :
    hilbert K (⇑f ∘ x) n = hilbert K x n := by
  rw [hilbert, hilbert, ← map_products]
  exact (Submodule.equivMapOfInjective f.toLinearMap hf _).finrank_eq.symm

lemma hilbert_map_le (f : A →ₐ[K] B) (n : ℕ) :
    hilbert K (⇑f ∘ x) n ≤ hilbert K x n := by
  rw [hilbert, hilbert, ← map_products]
  exact Submodule.finrank_map_le ..

omit [Finite σ] in
lemma hilbert_mono {x' : τ → A} (h : Set.range x ⊆ Set.range x') (n : ℕ) :
    hilbert K x n ≤ hilbert K x' n :=
  Submodule.finrank_mono (show productsLe K x n ≤ productsLe K x' n from
    pow_le_pow_left' (Submodule.span_mono (Set.insert_subset_insert h)) _)

lemma cut_hilbert [IsDomain A] (f : A →ₐ[K] B) {a : A} (ha : a ∈ productsLe K x D)
    (hne : a ≠ 0) (h0 : f a = 0) (n : ℕ) :
    hilbert K (⇑f ∘ x) n + hilbert K x n ≤ hilbert K x (n+D) := by
  let g := f.toLinearMap.domRestrict (productsLe K x (n+D))
  unfold hilbert
  rw [← g.finrank_range_add_finrank_ker]
  apply add_le_add
  · rw [LinearMap.range_domRestrict, map_products]
    apply Submodule.finrank_mono
    rintro z hz
    simpa [productsLe, pow_add] using Submodule.mul_mem_mul hz (one_productsLe K (⇑f ∘ x) D)
  · let l : productsLe K x n →ₗ[K] productsLe K x (n+D) :=
      (LinearMap.mulLeft K a).restrict (fun z hz => by
        simpa [productsLe, add_comm n, pow_add] using Submodule.mul_mem_mul ha hz)
    let i := l.codRestrict g.ker (fun z => by
      change f (a * z.val) = 0
      rw [map_mul, h0, zero_mul])
    exact i.finrank_le_finrank_of_injective fun _ _ e =>
      Subtype.ext (mul_left_cancel₀ hne (congrArg (Subtype.val ∘ Subtype.val) e))

lemma coeff_pos [Nontrivial A] (hp : IsHilbertPoly K x p) :
    0 < p.coeff p.natDegree := by
  obtain ⟨e, he, h⟩ := hp.degree_pos
  have : 0 < projectiveDegree p := by rw [h]; positivity
  exact pos_of_mul_pos_right this (Nat.cast_nonneg _)

omit [Finite σ] in
lemma cut [Nontrivial B] (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K y q)
    (he : ∀ n, hilbert K y n + hilbert K x n ≤ hilbert K x (n+D)) :
    q.natDegree < p.natDegree ∧
    (p.natDegree = q.natDegree + 1 → projectiveDegree q ≤ projectiveDegree p * D) := by
  have h : ∀ᶠ n : ℕ in atTop, q.eval (n : ℚ) ≤ p.eval (↑n + ↑D : ℚ) - p.eval (n : ℚ) := by
    filter_upwards [hq, hp, (tendsto_add_atTop_nat D).eventually hp] with n h1 h2 h3
    rw [h1, h2, ← Nat.cast_add, h3, le_sub_iff_add_le]
    exact_mod_cast he n
  refine ⟨?_, fun hd => cut_coeff hd h⟩
  by_contra! hle
  have g := (coeff_pos hq).trans_le (Growth.compare_coeff (q := Polynomial.taylor (D : ℚ) p - p) le_rfl
    ((Polynomial.natDegree_sub_le ..).trans (by simpa using hle)) (by simpa [Polynomial.taylor_eval] using h))
  rw [Polynomial.coeff_sub] at g
  rcases hle.eq_or_lt with h|h
  · rw [← h, Polynomial.coeff_taylor_natDegree, Polynomial.leadingCoeff, sub_self] at g
    exact lt_irrefl _ g
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt, h] at g

omit [Finite τ] in
lemma dom [Nontrivial A] (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K y q)
    (he : ∀ n, hilbert K x n ≤ hilbert K y n) :
    p.natDegree ≤ q.natDegree ∧
    (p.natDegree = q.natDegree → projectiveDegree p ≤ projectiveDegree q) := by
  have h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ) := by
    filter_upwards [hp, hq] with n h1 h2
    exact h1.trans_le ((Nat.cast_le.mpr (he n)).trans_eq h2.symm)
  refine ⟨Growth.compare_degree le_rfl (coeff_pos hp) h, fun hd => ?_⟩
  unfold projectiveDegree Polynomial.leadingCoeff
  rw [hd]
  exact mul_le_mul_of_nonneg_left (Growth.compare_coeff hd.le le_rfl h) (Nat.cast_nonneg _)

omit [Finite σ] in
lemma gen_iff :
    Algebra.adjoin K (Set.range x) = ⊤ ↔ Function.Surjective (aeval x : MvPolynomial σ K →ₐ[K] A) := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]

lemma ft (hx : Algebra.adjoin K (Set.range x) = ⊤) : Algebra.FiniteType K A :=
  Algebra.FiniteType.of_surjective _ (gen_iff.mp hx)

lemma dim [IsDomain A] (hx : Algebra.adjoin K (Set.range x) = ⊤) (hp : IsHilbertPoly K x p) :
    ringKrullDim A = p.natDegree := by
  have := ft hx
  have h := hp.trdeg_eq
  rw [hx, Subalgebra.topEquiv.trdeg_eq] at h
  rw [Algebra.FiniteType.ringKrullDim_eq_trdeg K, h]
  simp

lemma coheight (P : PrimeSpectrum A) :
    (Order.coheight P : WithBot ℕ∞) = ringKrullDim (A ⧸ P.asIdeal) := by
  rw [Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_eq_of_orderIso P.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus.symm

lemma section_degree [IsDomain A] (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : IsHilbertPoly K x p)
    {a : A} (ha : a ∈ productsLe K x D) (hne : a ≠ 0)
    (P : Ideal A) (hP : P ∈ (Ideal.span {a}).minimalPrimes)
    (hq : IsHilbertPoly K (⇑(Ideal.Quotient.mkₐ K P) ∘ x) q)
    (hy : Algebra.adjoin K (Set.range (⇑(Ideal.Quotient.mkₐ K P) ∘ x)) = ⊤) :
    p.natDegree = q.natDegree + 1 ∧ projectiveDegree q ≤ projectiveDegree p * D := by
  have := ft hx
  have := Algebra.FiniteType.isNoetherianRing K A
  have : P.IsPrime := hP.1.1
  obtain ⟨lt, ineq⟩ := cut hp hq (cut_hilbert _ ha hne (Ideal.Quotient.eq_zero_iff_mem.mpr
    (hP.1.2 (Ideal.subset_span rfl))))
  suffices h : p.natDegree ≤ q.natDegree + 1 from ⟨le_antisymm h lt, ineq (le_antisymm h lt)⟩
  let z : PrimeSpectrum A := ⟨P, this⟩
  have e := Algebra.FiniteType.height_add_coheight_eq K z
  rw [WithBot.coe_add, coheight, ← z.height_eq_orderHeight, dim hx hp, dim hy hq] at e
  have h := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
  have := e.symm.trans_le (add_le_add (WithBot.coe_le_coe.mpr h) le_rfl)
  rw [add_comm]
  exact_mod_cast this

lemma map_invariant [IsDomain A] [Nontrivial B] (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (f : A →ₐ[K] B) (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K (⇑f ∘ x) q)
    (hd : p.natDegree ≤ q.natDegree) : q = p := by
  apply hq.unique K
  suffices hf : Function.Injective f by simpa [IsHilbertPoly, hilbert_map_of_injective f hf] using hp
  rw [injective_iff_map_eq_zero]
  intro a h0
  by_contra hne
  obtain ⟨b, rfl⟩ := gen_iff.mp hx a
  exact (cut hp hq (cut_hilbert f (aeval_productsLe le_rfl x) hne h0)).1.not_ge hd

def cons (x : σ → A) (a : A) (i : Option σ) : A :=
  i.elim a x

lemma cons_aux [Nontrivial A] (a : A) (hp : IsHilbertPoly K x p)
    (hq : IsHilbertPoly K (cons x a) q) (hd : p.natDegree < q.natDegree)
    {S : Type*} [CommRing S] [Algebra K S] [IsDomain S] (x' : σ → S)
    (gen : Algebra.adjoin K (Set.range x') = ⊤)
    (f : S →ₐ[K] A) (hf : Function.Injective f) (hfx : ⇑f ∘ x' = x) :
    projectiveDegree p ≤ projectiveDegree q := by
  subst x
  let z : Option σ → Polynomial S := cons (Polynomial.C ∘ x') Polynomial.X
  let T := Algebra.adjoin K (Set.range z)
  have hz : T = ⊤ := by
    have hx : Polynomial.X ∈ T := Algebra.subset_adjoin ⟨none, rfl⟩
    have hc (a : S) : Polynomial.C a ∈ T := by
      have : Algebra.adjoin K (Set.range x') ≤ T.comap Polynomial.CAlgHom :=
        Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨some i, rfl⟩)
      rw [gen] at this
      exact this (show a ∈ (⊤ : Subalgebra K S) from trivial)
    apply top_unique
    rintro w -
    induction w using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => exact T.add_mem h₁ h₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact T.mul_mem (hc _) (T.pow_mem hx _)
  obtain ⟨r, hr⟩ := hilbert_exists K z

  have dr : r.natDegree = p.natDegree + 1 := by
    have := ft gen
    have := Algebra.FiniteType.isNoetherianRing K S
    have eq := (dim hz hr).symm
    have hp' : IsHilbertPoly K x' p := by
      simpa only [IsHilbertPoly, hilbert_map_of_injective f hf] using hp
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, dim gen hp'] at eq
    exact_mod_cast eq
  let ev (a : A) := Polynomial.aevalTower f a
  have eval (a : A) : ⇑(ev a) ∘ z = cons (⇑f ∘ x') a := by
    funext i
    cases i with
    | none => exact Polynomial.aevalTower_X f a
    | some i => exact Polynomial.aevalTower_C f a (x' i)
  rw [← eval] at hq
  rw [map_invariant hz (ev a) hr hq (by omega)]
  have ch := cut_hilbert (x := z) (D := 1) (ev 0) (by
      rw [productsLe, pow_one]; exact Submodule.subset_span (Or.inr ⟨none, rfl⟩))
    (Polynomial.X_ne_zero (R := S)) (Polynomial.aevalTower_X f 0)
  rw [eval] at ch
  have i := hilbert_mono (K := K) (x := ⇑f ∘ x') (x' := cons (⇑f ∘ x') 0)
    (Set.range_subset_iff.mpr fun i => ⟨some i, rfl⟩)
  simpa using (cut hr hp (D := 1) fun n => le_trans (Nat.add_le_add_right (i n) _) (ch n)).2 dr

lemma cons_mono [IsDomain A] (a : A) (hp : IsHilbertPoly K x p)
    (hq : IsHilbertPoly K (cons x a) q) : projectiveDegree p ≤ projectiveDegree q := by
  obtain ⟨hd, h⟩ := dom hp hq (hilbert_mono (Set.range_subset_iff.mpr fun i => ⟨some i, rfl⟩))
  rcases hd.eq_or_lt with hd|hd
  · exact h hd
  let S := Algebra.adjoin K (Set.range x)
  let x' : σ → S := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  refine cons_aux a hp hq hd x' ?_ S.val Subtype.val_injective rfl
  have h : S ≤ (Algebra.adjoin K (Set.range x')).map S.val :=
    Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact ⟨x' i, Algebra.subset_adjoin (Set.mem_range_self _), rfl⟩)
  refine top_unique fun b _ => ?_
  obtain ⟨c, hc, e⟩ := h b.property
  exact (Subtype.ext e : c = b) ▸ hc

theorem monotone [IsDomain A] {z : τ → A}
    (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K z q)
    (hx : Set.range x ⊆ Set.range z) : projectiveDegree p ≤ projectiveDegree q := by
  induction h : (Set.range z \ Set.range x).ncard using Nat.strong_induction_on generalizing σ p with
  | h n ih =>
    by_cases hz : Set.range z ⊆ Set.range x
    · obtain ⟨d, f⟩ := dom hp hq (hilbert_mono hx)
      exact f (le_antisymm d (dom hq hp (hilbert_mono hz)).1)

    obtain ⟨a, ha, hn⟩ := Set.not_subset.mp hz
    obtain ⟨r, hr⟩ := hilbert_exists K (cons x a)
    have lt : (Set.range z \ Set.range (cons x a)).ncard < n := by
      rw [← h]
      apply Set.ncard_lt_ncard _ ((Set.finite_range _).sdiff)
      refine ⟨?_, fun h => (h ⟨ha, hn⟩).2 ⟨none, rfl⟩⟩
      rintro b ⟨hb, hb'⟩
      refine ⟨hb, ?_⟩
      rintro ⟨i, rfl⟩
      exact hb' ⟨some i, rfl⟩
    refine (cons_mono a hp hr).trans (ih _ lt hr ?_ rfl)
    rintro _ ⟨-|i, rfl⟩
    · exact ha
    exact hx (Set.mem_range_self i)

end ImageDegree
end A158.Vendor
