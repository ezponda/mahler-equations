import CandidateI.PascalMultinomial

/-!
# Article I, Section 14: the opening and the examples after Theorem 14.1

* `symbol_series`, `polynomial_side`: the opening of Section 14: the coefficients of `F_B`, polynomial symbols, and the single
  seed `ι(z) = z` for equations with a polynomial right-hand side.
* `pascal_class`: `(1 - ∑_{p ∈ S} X_p)^{-1}` is regular at the origin and its class modulo polynomials is nonzero, for
  every nonempty `S`.
* `pascal_equation`: its series satisfies `G_S(z) = z + ∑_{p ∈ S} G_S(z^p)`.
* `fredholm_dilate`: for `a ≠ 0` the symbol `X^c/(1 - X^a)` on `ι(z) = z` gives the dilate `V_{s(c)} f_{s(a)}` of the
  Fredholm series `f_b = ∑_{n ≥ 0} z^{b^n}`.
No external input is used. The transcendence of the values is in `CandidateI.Sections.SparseExamplesInputs`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base Finset
open CandidateI.PascalMultinomial
open scoped Classical

namespace CandidateI.Sections
noncomputable section

variable {S : Alphabet}

theorem den_eq (S : Alphabet) : den S (fun _ => 1) = 1 - ∑ p : S, (MvPolynomial.X p : MvPolynomial S K) := by
  apply MvPolynomial.coe_injective S K
  change MvPolynomial.coeToMvPowerSeries.ringHom (den S fun _ => (1 : K)) =
    MvPolynomial.coeToMvPowerSeries.ringHom (1 - ∑ p : S, (MvPolynomial.X p : MvPolynomial S K))
  rw [den, map_add, map_one, map_sum, map_sub, map_one, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_C, MvPolynomial.coe_X, map_neg, map_one, neg_one_mul]

/-- The series `(1 - ∑_{p ∈ S} X_p)^{-1}`: the inverse exists and is unique. -/
theorem pascal_unique {B : RowRing S}
    (h : ((1 - ∑ p : S, (MvPolynomial.X p : MvPolynomial S K) : MvPolynomial S K) : RowRing S) * B = 1) :
    B = multinomialSeries S := by
  rw [← den_eq] at h
  calc B = (((den S (fun _ => 1) : MvPolynomial S K) : RowRing S) * multinomialSeries S) * B := by
        rw [den_mul_multinomial, one_mul]
    _ = multinomialSeries S * (((den S (fun _ => 1) : MvPolynomial S K) : RowRing S) * B) := by ring
    _ = multinomialSeries S := by rw [h, mul_one]

/-- **After Theorem 14.1**: "`B = (1 - ∑_i X_i)^{-1}` has nonzero class when `S ≠ ∅`". Here `B` is any row with
`(1 - ∑_i X_i) B = 1`; it is regular at the origin. Uses: none. Difference: none. -/
theorem pascal_class (ne : S.Nonempty) {B : RowRing S}
    (h : ((1 - ∑ p : S, (MvPolynomial.X p : MvPolynomial S K) : MvPolynomial S K) : RowRing S) * B = 1) :
    RegularOperator S B ∧ (Operators.polynomialRows S).mkQ B ≠ 0 := by
  refine ⟨⟨1, den S (fun _ => 1), origin _, by rw [den_eq, h, MvPolynomial.coe_one]⟩, fun zero => ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Operators.mem_polynomialRows] at zero
  obtain ⟨P, rfl⟩ := zero
  rw [← MvPolynomial.coe_mul, ← MvPolynomial.coe_one] at h
  have h' := MvPolynomial.coe_injective S K h
  obtain ⟨p, hp⟩ := ne
  -- `1 - ∑ X_i` vanishes at the unit vector of `p`
  have ev := congrArg (MvPolynomial.eval fun q : S => if q = ⟨p, hp⟩ then (1 : K) else 0) h'
  simp at ev

/-- **After Theorem 14.1**: "Its series `G_S` satisfies `G_S(z) = z + ∑_i G_S(z^{p_i})`". `operateRow hs B X` is `F_B`
for the seed `z`. Uses: none. Difference: none. -/
theorem pascal_equation (hs : PrimeSet S) {B : RowRing S}
    (h : ((1 - ∑ p : S, (MvPolynomial.X p : MvPolynomial S K) : MvPolynomial S K) : RowRing S) * B = 1) (n : ℕ) :
    let G := operateRow hs B PowerSeries.X
    PowerSeries.coeff n G = PowerSeries.coeff n (PowerSeries.X : Series) +
      ∑ p : S, if (p : ℕ) ∣ n then PowerSeries.coeff (n / p) G else 0 := by
  intro G
  have hB := pascal_unique h
  subst hB
  have one : index S 0 = 1 := by simp [index]
  have single (p : S) : index S (Finsupp.single p 1) = p := by
    unfold index
    rw [Finset.prod_eq_single p (fun q _ hq => by rw [Finsupp.single_eq_of_ne hq, pow_zero])
      (fun h => absurd (mem_univ p) h), Finsupp.single_eq_same, pow_one]
  by_cases hn : n ∈ Set.range (index S)
  · obtain ⟨e, rfl⟩ := hn
    have term (p : S) : (if (p : ℕ) ∣ index S e then PowerSeries.coeff (index S e / p) G else 0) =
        ((if Finsupp.single p 1 ≤ e then Nat.multinomial univ ⇑(e - Finsupp.single p 1 : ↥S →₀ ℕ) else 0 : ℕ) : K) := by
      have pp := hs p.val p.property
      by_cases hp : Finsupp.single p 1 ≤ e
      · have split : index S e = p * index S (e - Finsupp.single p 1) := by
          rw [← single p, ← indexAdd, add_tsub_cancel_of_le hp]
        rw [ite_eq_left hp, ite_eq_left (split ▸ dvd_mul_right _ _), split, Nat.mul_div_cancel_left _ pp.pos]
        exact coeff_operateRow_X hs _ _
      · rw [ite_eq_right hp, ite_eq_right, Nat.cast_zero]
        intro dvd
        obtain ⟨q, -, hq⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dvd
        have := (Nat.prime_dvd_prime_iff_eq pp (hs q.val q.property)).mp (pp.dvd_of_dvd_pow hq)
        obtain rfl : p = q := Subtype.ext this
        refine hp (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_))
        rw [h0, pow_zero] at hq
        exact pp.one_lt.ne' (Nat.dvd_one.mp hq)
    rw [Finset.sum_congr rfl fun p _ => term p, coeff_operateRow_X, coeff_multinomialSeries, PowerSeries.coeff_X]
    by_cases he : e = 0
    · subst he
      rw [ite_eq_left one]
      simp [Nat.multinomial]
    · rw [ite_eq_right (fun h => he (indexInj hs (h.trans one.symm))), zero_add, multinomial_rec e he]
      push_cast
      rfl
  · rw [coeff_operateRow_X_zero hs _ hn, PowerSeries.coeff_X,
      ite_eq_right (fun h => hn ⟨0, one.trans h.symm⟩), zero_add, Finset.sum_eq_zero]
    intro p _
    by_cases dvd : (p : ℕ) ∣ n
    · rw [ite_eq_left dvd]
      refine coeff_operateRow_X_zero hs _ ?_
      rintro ⟨e, he⟩
      refine hn ⟨Finsupp.single p 1 + e, ?_⟩
      rw [indexAdd, single, he, Nat.mul_div_cancel' dvd]
    · rw [ite_eq_right dvd]

/-- The row `X^c/(1 - X^a) = ∑_k X^{c + k a}`. -/
theorem fredholm_row {a c : S →₀ ℕ} (ha : a ≠ 0) {B : RowRing S}
    (h : (1 - MvPowerSeries.monomial a (1 : K)) * B = MvPowerSeries.monomial c 1) (e : S →₀ ℕ) :
    MvPowerSeries.coeff e B = if ∃ k : ℕ, e = c + k • a then 1 else 0 := by
  let B' : RowRing S := fun e => if ∃ k : ℕ, e = c + k • a then 1 else 0
  have cB (e : S →₀ ℕ) : MvPowerSeries.coeff e B' = if ∃ k : ℕ, e = c + k • a then 1 else 0 := rfl
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp ha
  have ap : 0 < a p := Nat.pos_of_ne_zero hp
  have eq : (1 - MvPowerSeries.monomial a (1 : K)) * B' = MvPowerSeries.monomial c 1 := by
    ext e
    rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul, one_mul, cB, cB,
      MvPowerSeries.coeff_monomial]
    by_cases ec : e = c
    · subst ec
      rw [ite_eq_left ⟨0, by simp⟩, ite_eq_left rfl]
      split_ifs with le hk
      · obtain ⟨k, hk⟩ := hk
        have h1 := DFunLike.congr_fun hk p
        have h2 := le p
        simp only [Finsupp.tsub_apply, Finsupp.add_apply] at h1
        omega
      · exact sub_zero _
      · exact sub_zero _
    · rw [ite_eq_right ec]
      by_cases hk : ∃ k : ℕ, e = c + k • a
      · obtain ⟨k, rfl⟩ := hk
        rcases k with _ | k
        · exact absurd (by simp) ec
        · have e1 : c + (k + 1) • a = a + (c + k • a) := by rw [succ_nsmul]; abel
          rw [ite_eq_left ⟨k + 1, rfl⟩, e1, ite_eq_left (le_self_add), add_tsub_cancel_left,
            ite_eq_left ⟨k, rfl⟩, sub_self]
      · rw [ite_eq_right hk]
        by_cases le : a ≤ e
        · rw [ite_eq_left le, ite_eq_right, sub_zero]
          rintro ⟨k, h'⟩
          refine hk ⟨k + 1, ?_⟩
          rw [← add_tsub_cancel_of_le le, h', succ_nsmul]
          abel
        · rw [ite_eq_right le, sub_zero]
  have unit : IsUnit (1 - MvPowerSeries.monomial a (1 : K) : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_monomial, ite_eq_right (Ne.symm ha), sub_zero]
    exact isUnit_one
  rw [unit.mul_left_cancel (h.trans eq.symm), cB]

/-- **After Theorem 14.1**: "Each symbol `X^c/(1 - X^a)` with `a ≠ 0` on `ι` gives the dilate `V_{s(c)} f_{s(a)}` of the
Fredholm series `f_b = ∑_{n ≥ 0} z^{b^n}`". Uses: none. Difference: none. -/
theorem fredholm_dilate (hs : PrimeSet S) {a c : S →₀ ℕ} (ha : a ≠ 0) {B : RowRing S}
    (h : (1 - MvPowerSeries.monomial a (1 : K)) * B = MvPowerSeries.monomial c 1) :
    1 < index S a ∧
    operateRow hs B PowerSeries.X = PowerSeries.subst (PowerSeries.X ^ index S c : Series)
      (PowerSeries.mk fun n => if ∃ k : ℕ, n = index S a ^ k then (1 : K) else 0) := by
  have ipos (e : S →₀ ℕ) : 0 < index S e := Finset.prod_pos fun p _ => pow_pos (hs p.val p.property).pos _
  have one : index S 0 = 1 := by simp [index]
  have ipow (k : ℕ) : index S (k • a) = index S a ^ k := by
    unfold index
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul]
  refine ⟨lt_of_le_of_ne (ipos a) fun e => ha (indexInj hs (e.symm.trans one.symm)), ?_⟩
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_subst_X_pow (ipos c).ne', Algebra.algebraMap_self_apply]
  by_cases hn : n ∈ Set.range (index S)
  · obtain ⟨e, rfl⟩ := hn
    rw [coeff_operateRow_X, fredholm_row ha h]
    by_cases hk : ∃ k : ℕ, e = c + k • a
    · obtain ⟨k, rfl⟩ := hk
      rw [ite_eq_left ⟨k, rfl⟩, indexAdd, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (ipos c),
        PowerSeries.coeff_mk, ite_eq_left ⟨k, ipow k⟩]
    · rw [ite_eq_right hk]
      by_cases dvd : index S c ∣ index S e
      · rw [ite_eq_left dvd, PowerSeries.coeff_mk, ite_eq_right]
        rintro ⟨k, hk'⟩
        refine hk ⟨k, indexInj hs ?_⟩
        rw [indexAdd, ipow, ← hk', Nat.mul_div_cancel' dvd]
      · rw [ite_eq_right dvd]
  · rw [coeff_operateRow_X_zero hs _ hn]
    by_cases dvd : index S c ∣ n
    · rw [ite_eq_left dvd, PowerSeries.coeff_mk, ite_eq_right]
      rintro ⟨k, hk⟩
      refine hn ⟨c + k • a, ?_⟩
      rw [indexAdd, ipow, ← hk, Nat.mul_div_cancel' dvd]
    · rw [ite_eq_right dvd]

/-- **Section 14, opening**: "`F_B(z) = ∑_{a ∈ ℕ^S} [X^a]B z^{s(a)}`" and "A polynomial symbol gives a polynomial in `z`".
Uses: none. Difference: none. -/
theorem symbol_series (hs : PrimeSet S) (B : RowRing S) :
    (∀ a : S →₀ ℕ, PowerSeries.coeff (index S a) (operateRow hs B PowerSeries.X) = MvPowerSeries.coeff a B) ∧
    (∀ n : ℕ, (∀ a, n ≠ index S a) → PowerSeries.coeff n (operateRow hs B PowerSeries.X) = 0) ∧
    ∀ N : MvPolynomial S K, B = (N : RowRing S) →
      ∃ Q : Polynomial K, operateRow hs B PowerSeries.X = (Q : Series) := by
  refine ⟨coeff_operateRow_X hs B, fun n hn => coeff_operateRow_X_zero hs B ?_, ?_⟩
  · rintro ⟨a, rfl⟩
    exact hn a rfl
  rintro N rfl
  refine ⟨∑ e ∈ N.support, Polynomial.monomial (index S e) (N.coeff e), ?_⟩
  refine PowerSeries.ext fun n => ?_
  rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ Set.range (index S)
  · obtain ⟨a, rfl⟩ := hn
    rw [coeff_operateRow_X, MvPolynomial.coeff_coe]
    have inj (e : S →₀ ℕ) : index S e = index S a ↔ e = a := (indexInj hs).eq_iff
    simp only [inj, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact MvPolynomial.notMem_support_iff.mp h
  · rw [coeff_operateRow_X_zero hs _ hn]
    exact (Finset.sum_eq_zero fun e _ => ite_eq_right fun h => hn ⟨e, h⟩).symm

/-- **Section 14, opening**: "By the normal form of Corollary 2.3, a polynomial right-hand side uses just this seed after
adjoining the prime factors of the finitely many exponents on the right". If `P(V) F = R` with `P ≠ 0`, `F(0) = 0` and `R` a
polynomial, then over `T = S ∪ {p : p ∣ n for an exponent n of R}` there are a polynomial `A` with `R = A(V) z` and a regular `B`
with `P B = A` and `F = F_B`. Uses: none. Difference: none. -/
theorem polynomial_side (hs : PrimeSet S) {P : MvPolynomial S K} (hP : P ≠ 0) {f : Series}
    (hf : PowerSeries.constantCoeff f = 0) {R : Polynomial K} (eq : applyOp S P f = (R : Series))
    {T : Alphabet} (hT : T = S ∪ R.support.biUnion Nat.primeFactors) :
    ∃ (sub : S ⊆ T) (ht : PrimeSet T) (A : MvPolynomial T K) (B : RowRing T),
      applyOp T A PowerSeries.X = (R : Series) ∧ RegularOperator T B ∧
      ((widen sub P : MvPolynomial T K) : RowRing T) * B = (A : RowRing T) ∧
      f = operateRow ht B PowerSeries.X := by
  have sub : S ⊆ T := hT ▸ Finset.subset_union_left
  have sub' : I4Base.extra R ⊆ T := hT ▸ Finset.subset_union_right
  have ht : PrimeSet T := by
    intro p hp
    rw [hT] at hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hs p h
    · obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.mp h
      exact (Nat.mem_primeFactors.mp hd).1
  obtain ⟨A, hA⟩ := encode ht R (by rw [← eq, opNormalized _ hf]) sub'
  have step := (widenAction hs ht sub P hf).trans (eq.trans hA.symm)
  obtain ⟨reg, form⟩ := singleSeed ht hf (widenNe sub hP) step
  refine ⟨sub, ht, A, _, hA, reg, ?_, form⟩
  -- the product: both sides have the same series
  have one : PrimitiveIndex T 1 :=
    ⟨one_pos, fun p h => (ht p.val p.property).one_lt.ne' (Nat.dvd_one.mp h)⟩
  rw [← rowAction ht one, step, ← operateRow_polynomial ht A (by simp)]
  refine MvPowerSeries.ext fun a => ?_
  rw [profileCoeff, mul_one]
  exact coeff_operateRow_X ht _ a

end
end CandidateI.Sections
