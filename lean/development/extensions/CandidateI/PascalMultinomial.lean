import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.NamedCompositions
import ArticleOne.I4DescensoRotationAction

/-!
# The coefficients of the sparse Pascal series (Theorem 14.1, the displayed series)

For a finite set `T` of primes, `G_T = I4Dispersa.sparsePascalSeries T` is the series of the
symbol `(1 - ∑_{p ∈ T} X_p)⁻¹` applied to the seed `z`. Here:

* `multinomial_rec`: `m(e) = ∑_{p, e_p ≥ 1} m(e - δ_p)` for `e ≠ 0`, `m(e) = (∑ e)! / ∏ e_p!`;
* `pascal_inverse`: the inverse of `1 - ∑ X_p` has coefficients `m(e)`;
* `pascal_coeff`, `pascal_coeff_zero`: `[z^{index e}] G_T = m(e)`, and `[z^n] G_T = 0` when `n`
  is not of the form `index e`;
* `pascal_hasSum`: `G_T(z) = ∑_e m(e) z^{index e}` for `|z| < 1`;
* `pascal_two_thirds_series`: the displayed series of Theorem 14.1,
  `G_{2,3,5}(2/3) = ∑_{a,b,c} (a+b+c)!/(a! b! c!) (2/3)^{2^a 3^b 5^c}` (indexed by `e : T →₀ ℕ`);
* `pascal_two_thirds_printed`: this sum is transcendental (with the bound of Matveev supplied by
  `Port103.realQ`, through `CandidateI.NamedCompositions.pascalTwoThirds`).
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base Finset
open scoped Classical

namespace CandidateI.PascalMultinomial

noncomputable section

variable {S : Alphabet}

/-- Pascal's rule for multinomial coefficients. -/
theorem multinomial_rec (e : S →₀ ℕ) (he : e ≠ 0) :
    Nat.multinomial univ e =
      ∑ p : S, if Finsupp.single p 1 ≤ e then Nat.multinomial univ ⇑(e - Finsupp.single p 1 : ↥S →₀ ℕ) else 0 := by
  have key (p : S) : (∏ q : S, (e q).factorial) *
      (if Finsupp.single p 1 ≤ e then Nat.multinomial univ ⇑(e - Finsupp.single p 1 : ↥S →₀ ℕ) else 0) =
      e p * (∑ q : S, e q - 1).factorial := by
    by_cases h : Finsupp.single p 1 ≤ e
    · rw [ite_eq_left h]
      have hp : 1 ≤ e p := by simpa using h p
      set e' := e - Finsupp.single p 1 with he'
      have ev (q : S) : e' q = e q - (if q = p then 1 else 0) := by
        rw [he', Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hq : q = p
        · subst hq; simp
        · rw [ite_eq_right (Ne.symm hq), ite_eq_right hq]
      have fact (q : S) : (e q).factorial = (e' q).factorial * (if q = p then e p else 1) := by
        rw [ev q]
        by_cases hq : q = p
        · subst hq
          rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm]
          exact (Nat.mul_factorial_pred (by omega)).symm
        · rw [ite_eq_right hq, ite_eq_right hq, Nat.sub_zero, mul_one]
      have sum : ∑ q : S, e q = ∑ q : S, e' q + 1 := by
        have : ∀ q : S, e q = e' q + (if q = p then 1 else 0) := by
          intro q
          rw [ev q]
          by_cases hq : q = p
          · subst hq; rw [ite_eq_left rfl]; omega
          · rw [ite_eq_right hq]; omega
        rw [Finset.sum_congr rfl fun q _ => this q, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      have prod : ∏ q : S, (e q).factorial = (∏ q : S, (e' q).factorial) * e p := by
        rw [Finset.prod_congr rfl fun q _ => fact q, Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp
      rw [prod, sum, Nat.add_sub_cancel, mul_comm (∏ q : S, (e' q).factorial) (e p), mul_assoc,
        Nat.multinomial_spec]
    · rw [ite_eq_right h]
      have : e p = 0 := by
        by_contra hne
        exact h (Finsupp.single_le_iff.mpr (by omega))
      rw [this]
      simp
  have pos : 0 < ∏ q : S, (e q).factorial := Finset.prod_pos fun q _ => Nat.factorial_pos _
  have sumpos : 1 ≤ ∑ q : S, e q := by
    obtain ⟨q, hq⟩ := Finsupp.ne_iff.mp he
    exact le_trans (Nat.one_le_iff_ne_zero.mpr hq)
      (Finset.single_le_sum (fun q _ => Nat.zero_le (e q)) (mem_univ q))
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.multinomial_spec, Finset.mul_sum, Finset.sum_congr rfl fun p _ => key p,
    ← Finset.sum_mul, ← Nat.mul_factorial_pred (by omega)]

/-- The series with coefficients the multinomial coefficients. -/
def multinomialSeries (S : Alphabet) : RowRing S := fun e => (Nat.multinomial univ e : K)

theorem coeff_multinomialSeries (e : S →₀ ℕ) :
    MvPowerSeries.coeff e (multinomialSeries S) = (Nat.multinomial univ e : K) := rfl

/-- `(1 - ∑ X_p) · ∑_e m(e) X^e = 1`. -/
theorem den_mul_multinomial :
    ((den S (fun _ => 1) : MvPolynomial S K) : RowRing S) * multinomialSeries S = 1 := by
  have hden : ((den S (fun _ => 1) : MvPolynomial S K) : RowRing S) =
      1 - ∑ p : S, MvPowerSeries.X p := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (den S fun _ => (1 : K)) = _
    rw [den, map_add, map_one, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X,
      map_neg, map_one, neg_one_mul]
  ext e
  rw [hden, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
  simp only [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul,
    coeff_multinomialSeries, MvPowerSeries.coeff_one]
  by_cases he : e = 0
  · subst he
    simp [Nat.multinomial]
  · rw [ite_eq_right he, multinomial_rec e he]
    push_cast
    simp

/-- The coefficient of `z^{index e}` in the series of a row `B` applied to the seed `z` is
`[X^e] B`; the other coefficients vanish. -/
theorem coeff_operateRow_X (hs : PrimeSet S) (B : RowRing S) (e : S →₀ ℕ) :
    PowerSeries.coeff (index S e) (operateRow hs B PowerSeries.X) = MvPowerSeries.coeff e B := by
  have one : PrimitiveIndex S 1 :=
    ⟨one_pos, fun p h => (hs p.val p.property).one_lt.ne' (Nat.dvd_one.mp h)⟩
  have hX : profile S 1 PowerSeries.X = 1 := by
    ext a
    rw [profileCoeff, mul_one, PowerSeries.coeff_X, MvPowerSeries.coeff_one]
    have : index S a = 1 ↔ a = 0 := by
      constructor
      · intro h
        apply indexInj hs
        rw [h]
        simp [index]
      · rintro rfl
        simp [index]
    by_cases ha : a = 0
    · rw [ite_eq_left (this.mpr ha), ite_eq_left ha]
    · rw [ite_eq_right (fun h => ha (this.mp h)), ite_eq_right ha]
  have h := congrArg (MvPowerSeries.coeff e) (operateRow_profile hs B PowerSeries.X one)
  rw [hX, mul_one, profileCoeff, mul_one] at h
  exact h

theorem coeff_operateRow_X_zero (hs : PrimeSet S) (B : RowRing S) {n : ℕ}
    (hn : n ∉ Set.range (index S)) :
    PowerSeries.coeff n (operateRow hs B PowerSeries.X) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact operateRow_zeroCoeff hs B _
  obtain ⟨a, y, hy, rfl⟩ := factorIndex hs pos
  have y1 : y ≠ 1 := by
    rintro rfl
    exact hn ⟨a, by simp⟩
  have hX : profile S y PowerSeries.X = 0 := by
    ext x
    rw [profileCoeff, PowerSeries.coeff_X, map_zero, ite_eq_right]
    intro h
    exact y1 (Nat.eq_one_of_mul_eq_one_left h)
  have h := congrArg (MvPowerSeries.coeff a) (operateRow_profile hs B PowerSeries.X hy)
  rw [hX, mul_zero, profileCoeff, map_zero] at h
  exact h

variable (T : I4Dispersa.PrimeAlphabet)

/-- The symbol of the sparse Pascal series is the multinomial series. -/
theorem pascal_symbol :
    I4Dispersa.sparsePascalSeries T =
      operateRow T.property.1 (multinomialSeries T.val) PowerSeries.X := by
  obtain ⟨B, hB, eq⟩ := I4Dispersa.sparsePascalSymbol T
  have : B = multinomialSeries T.val := by
    calc B = (((den T.val (fun _ => 1) : MvPolynomial T.val K) : RowRing T.val) *
          multinomialSeries T.val) * B := by rw [den_mul_multinomial, one_mul]
      _ = multinomialSeries T.val *
          (((den T.val (fun _ => 1) : MvPolynomial T.val K) : RowRing T.val) * B) := by ring
      _ = multinomialSeries T.val := by rw [hB, mul_one]
  rw [eq, this]

/-- `[z^{index e}] G_T = (∑ e)! / ∏ e_p!`. -/
theorem pascal_coeff (e : T.val →₀ ℕ) :
    PowerSeries.coeff (index T.val e) (I4Dispersa.sparsePascalSeries T) =
      (Nat.multinomial univ e : K) := by
  rw [pascal_symbol, coeff_operateRow_X]
  rfl

theorem pascal_coeff_zero {n : ℕ} (hn : n ∉ Set.range (index T.val)) :
    PowerSeries.coeff n (I4Dispersa.sparsePascalSeries T) = 0 := by
  rw [pascal_symbol]
  exact coeff_operateRow_X_zero _ _ hn

/-- `G_T` is a solution on `T` (the symbol is regular: `(1 - ∑ X_p) B = 1`). -/
theorem pascal_solution : SolutionOn T.val (I4Dispersa.sparsePascalSeries T) := by
  rw [pascal_symbol]
  have hx : AllowedRHS PowerSeries.X :=
    ⟨by simp, Polynomial.X, 1, ⟨by simp, by simp⟩, by simp [Cyclotomic]⟩
  exact I4Descenso.PrintedRotation.regularRowSolution T.property.1
    ⟨1, den T.val (fun _ => 1), origin _, by rw [den_mul_multinomial, MvPolynomial.coe_one]⟩ hx

/-- **`G_T(z) = ∑_e (∑ e)!/∏ e_p! · z^{index e}`** for `|z| < 1`. -/
theorem pascal_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun e : T.val →₀ ℕ => (Nat.multinomial univ e : ℂ) * z ^ index T.val e)
      (germ (I4Dispersa.sparsePascalSeries T) z) := by
  have summ : Summable (term (I4Dispersa.sparsePascalSeries T) z) :=
    Summable.of_norm (converges (pascal_solution T) z hz)
  have hs : HasSum (term (I4Dispersa.sparsePascalSeries T) z)
      (germ (I4Dispersa.sparsePascalSeries T) z) := summ.hasSum
  have inj := indexInj T.property.1
  rw [← inj.hasSum_iff (fun n hn => by rw [term, pascal_coeff_zero T hn, map_zero, zero_mul])]
    at hs
  convert hs using 1
  funext e
  simp only [Function.comp, term, pascal_coeff, map_natCast]

/-- **The displayed series of Theorem 14.1**: in the given complex embedding,
`G_{2,3,5}(2/3) = ∑_{e} (e_2+e_3+e_5)!/(e_2! e_3! e_5!) (2/3)^{2^{e_2} 3^{e_3} 5^{e_5}}`. -/
theorem pascal_two_thirds_series :
    HasSum (fun e : I4Dispersa.threePrimes.val →₀ ℕ =>
        (Nat.multinomial univ e : ℂ) * (2/3 : ℂ) ^ index I4Dispersa.threePrimes.val e)
      (germ (I4Dispersa.sparsePascalSeries I4Dispersa.threePrimes) (embed (2/3))) := by
  have e23 : embed (2/3) = (2/3 : ℂ) := by rw [map_div₀, map_ofNat, map_ofNat]
  have hz : ‖(2/3 : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  rw [e23]
  exact pascal_hasSum I4Dispersa.threePrimes hz

/-- **Theorem 14.1, the example as printed**: the sum of the displayed series,
`∑_{a,b,c} (a+b+c)!/(a! b! c!) (2/3)^{2^a 3^b 5^c}`, is transcendental. Matveev's bound is
supplied by `Port103.realQ` (through `CandidateI.NamedCompositions.pascalTwoThirds`). -/
theorem pascal_two_thirds_printed [ExternalInput.Logarithms] :
    Transcendental K (∑' e : I4Dispersa.threePrimes.val →₀ ℕ,
      (Nat.multinomial univ e : ℂ) * (2/3 : ℂ) ^ index I4Dispersa.threePrimes.val e) := by
  rw [pascal_two_thirds_series.tsum_eq]
  exact CandidateI.NamedCompositions.pascalTwoThirds

end

end CandidateI.PascalMultinomial
