import CandidateI.Printed.SparseBands
import ArticleOne.I4BaseOperators

/-!
# Proposition 17.2 (`bandfailure`): the example lies outside the rational operators

Article I, Section 17 (`question.tex`), last sentence of the paragraph after the proof of Proposition 17.2:
"It lies outside the rational operators of Theorem 2.1."

Both statements are for any weight `ω : ℕ → ℕ` on the powers of two whose values `ω(2^e)` satisfy no eventual
linear recurrence over `K`, a property that `bandfailure_weights` gives for its three weights.

* `row_not_rational`: if `2 ∈ S`, the operator `∑_s ω(s) V_s`, that is the row `e ↦ ω(s(e))`, is not
  `N/D` with polynomials `N, D` and `D(0) = 1`;
* `series_not_action`: the function `∑_s ω(s) Θ_{0,1}(z^s)` is not `∑_Θ B_Θ(V) Θ` with rational `B_Θ`, for any
  finite set of primes `S` and any finite list of seeds;
* `bandfailure_outside`: Proposition 17.2 with these two properties for the same weights.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators Finset I4Contacto
open CandidateI.Orbits CandidateI.Orbits.SmallWeights
open scoped Classical

noncomputable section
namespace CandidateI.Printed.SparseBands

/-- The values `ω(2^e)` satisfy an eventual linear recurrence over `K`. -/
def Recurrent (ω : ℕ → ℕ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → K) (e₀ : ℕ), ∀ e, e₀ ≤ e →
    (ω (2 ^ (e + r)) : K) = ∑ j : Fin r, c j * (ω (2 ^ (e + j.val)) : K)

/-- `∑_e ω(2^e) X^e`. -/
def dyadicSeries (ω : ℕ → ℕ) : Series := PowerSeries.mk fun e => (ω (2 ^ e) : K)

/-- The coefficients of a rational function satisfy an eventual linear recurrence. -/
theorem recurrent_of_rational {ω : ℕ → ℕ} (h : dyadicSeries ω ∈ rational) : Recurrent ω := by
  obtain ⟨N, D, hD, eq⟩ := h
  have d0 : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  let u : ℕ → K := fun n => (ω (2 ^ n) : K)
  let r := D.natDegree
  refine ⟨r, fun j => -(D.coeff (r - j.val) / D.coeff 0), N.natDegree + 1, fun e he => ?_⟩
  have h := congrArg (PowerSeries.coeff (e + r)) eq
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have cut : ∑ k ∈ range (r + 1), D.coeff k * u (e + r - k) = 0 := by
    rw [← h]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun k hk => ?_) fun k _ => ?_
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      change PowerSeries.coeff k (D : Series) * _ = 0
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · change _ = PowerSeries.coeff k (D : Series) * PowerSeries.coeff (e + r - k) (dyadicSeries ω)
      rw [Polynomial.coeff_coe, dyadicSeries, PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ', Nat.sub_zero] at cut
  change u (e + r) = ∑ j : Fin r, -(D.coeff (r - j.val) / D.coeff 0) * u (e + j.val)
  rw [Fin.sum_univ_eq_sum_range (fun j => -(D.coeff (r - j) / D.coeff 0) * u (e + j)) r,
    ← Finset.sum_range_reflect]
  have term : ∑ j ∈ range r, -(D.coeff (r - (r - 1 - j)) / D.coeff 0) * u (e + (r - 1 - j)) =
      -(∑ k ∈ range r, D.coeff (k + 1) * u (e + r - (k + 1))) / D.coeff 0 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [show r - (r - 1 - j) = j + 1 by omega, show e + (r - 1 - j) = e + r - (j + 1) by omega]
    ring
  rw [term, eq_div_iff d0]
  linear_combination cut

theorem rational_mul {f g : Series} (hf : f ∈ rational) (hg : g ∈ rational) : f * g ∈ rational := by
  obtain ⟨N, D, hD, ef⟩ := hf
  obtain ⟨M, E, hE, eg⟩ := hg
  refine ⟨N * M, D * E, by rw [Polynomial.eval_mul]; exact mul_ne_zero hD hE, ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_mul, ← ef, ← eg]
  ring

theorem rational_polynomial (P : Polynomial K) : (P : Series) ∈ rational :=
  ⟨P, 1, by simp, by simp⟩

theorem rational_geometric (c : K) : (PowerSeries.mk fun n => c ^ n : Series) ∈ rational := by
  refine ⟨1, 1 - Polynomial.C c * Polynomial.X, by simp, PowerSeries.ext fun n => ?_⟩
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right n.succ_ne_zero, pow_succ, mul_comm, sub_self]

section Axis
variable {S : Alphabet}

/-- The row `B` with the variables other than `X_p` equal to zero. -/
def axis (p : S) (B : RowRing S) : Series :=
  PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single p n) B

theorem coeff_axis (p : S) (B : RowRing S) (n : ℕ) :
    PowerSeries.coeff n (axis p B) = MvPowerSeries.coeff (Finsupp.single p n) B := PowerSeries.coeff_mk _ _

theorem axis_mul (p : S) (A B : RowRing S) : axis p (A * B) = axis p A * axis p B := by
  refine PowerSeries.ext fun n => ?_
  rw [axis, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finsupp.antidiagonal_single, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [axis, axis, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rfl

theorem axis_polynomial (p : S) (P : MvPolynomial S K) :
    ∃ Q : Polynomial K, axis p (P : RowRing S) = Q := by
  refine ⟨∑ n ∈ range (P.totalDegree + 1), Polynomial.monomial n (P.coeff (Finsupp.single p n)),
    PowerSeries.ext fun n => ?_⟩
  rw [axis, PowerSeries.coeff_mk, MvPolynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra c
    have le := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr c)
    rw [Finsupp.sum_single_index rfl] at le
    exact h (Finset.mem_range.mpr (by omega))

theorem axis_rational (p : S) {B : RowRing S} (hB : RegularOperator S B) : axis p B ∈ rational := by
  obtain ⟨N, D, one, eq⟩ := hB
  obtain ⟨Q, hQ⟩ := axis_polynomial p N
  obtain ⟨E, hE⟩ := axis_polynomial p D
  refine ⟨Q, E, ?_, by rw [← hE, ← hQ, ← axis_mul, eq]⟩
  have h := congrArg (PowerSeries.coeff 0) hE
  rw [axis, PowerSeries.coeff_mk, Finsupp.single_zero, MvPolynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero] at h
  rw [← h]
  change MvPolynomial.constantCoeff D ≠ 0
  rw [one]
  exact one_ne_zero

theorem index_single (p : S) (n : ℕ) : index S (Finsupp.single p n) = p.val ^ n := by
  rw [index, Finset.prod_eq_single p]
  · rw [Finsupp.single_eq_same]
  · intro y _ h
    rw [Finsupp.single_apply, ite_eq_right h.symm, pow_zero]
  · exact fun h => absurd (Finset.mem_univ p) h

/-- **After Proposition 17.2**, for the operators: if `2 ∈ S` and the values `ω(2^e)` satisfy no eventual
linear recurrence, then `∑_s ω(s) V_s` is not a rational operator `N/D`, `D(0) = 1`. Uses: none. -/
theorem row_not_rational {ω : ℕ → ℕ} (h : ¬ Recurrent ω) (two : 2 ∈ S) :
    ¬ RegularOperator S fun e => (ω (index S e) : K) := by
  intro reg
  refine h (recurrent_of_rational ?_)
  let row : RowRing S := fun e => (ω (index S e) : K)
  have value (e : S →₀ ℕ) : MvPowerSeries.coeff e row = (ω (index S e) : K) := rfl
  have e : dyadicSeries ω = axis (⟨2, two⟩ : S) row := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_axis, value, index_single, dyadicSeries, PowerSeries.coeff_mk]
  rw [e]
  exact axis_rational _ reg

/-- The coefficients at the powers of two of `B(V) Θ`, for a rational `B`, are those of a rational
function. -/
theorem dyadic_term (hs : PrimeSet S) {B : RowRing S} (hB : RegularOperator S B) (Θ : Option Label) :
    (PowerSeries.mk fun n => PowerSeries.coeff (2 ^ n) (operateRow hs B (basisSeed Θ)) : Series) ∈
      rational := by
  have value (m : ℕ) (hm : m ≠ 0) : PowerSeries.coeff m (basisSeed Θ) = seedSequence Θ m := by
    rw [basisSeed, seed, PowerSeries.coeff_mk, ite_eq_right hm]
  by_cases two : 2 ∈ S
  · have prim : PrimitiveIndex S 1 :=
      ⟨one_pos, fun p h => (hs p.val p.property).one_lt.ne' (Nat.dvd_one.mp h)⟩
    have e : (PowerSeries.mk fun n => PowerSeries.coeff (2 ^ n) (operateRow hs B (basisSeed Θ)) : Series) =
        axis (⟨2, two⟩ : S) B * PowerSeries.mk fun n => seedSequence Θ 2 ^ n := by
      have s : (PowerSeries.mk fun n => seedSequence Θ 2 ^ n : Series) =
          axis (⟨2, two⟩ : S) (profile S 1 (basisSeed Θ)) := by
        refine PowerSeries.ext fun n => ?_
        rw [axis, PowerSeries.coeff_mk, PowerSeries.coeff_mk, profileCoeff, mul_one, index_single,
          value _ (pow_ne_zero n two_ne_zero), map_pow]
      rw [s, ← axis_mul, ← operateRow_profile hs B _ prim]
      refine PowerSeries.ext fun n => ?_
      rw [axis, PowerSeries.coeff_mk, PowerSeries.coeff_mk, profileCoeff, mul_one, index_single]
    rw [e]
    exact rational_mul (axis_rational _ hB) (rational_geometric _)
  · have e : (PowerSeries.mk fun n => PowerSeries.coeff (2 ^ n) (operateRow hs B (basisSeed Θ)) : Series) =
        MvPowerSeries.constantCoeff B • PowerSeries.mk fun n => seedSequence Θ 2 ^ n := by
      refine PowerSeries.ext fun n => ?_
      have prim : PrimitiveIndex S (2 ^ n) := by
        refine ⟨pow_pos two_pos n, fun p h => two ?_⟩
        have h := (Nat.prime_dvd_prime_iff_eq (hs p.val p.property) Nat.prime_two).mp
          ((hs p.val p.property).dvd_of_dvd_pow h)
        rw [← h]
        exact p.property
      have zero (f : Series) : PowerSeries.coeff (2 ^ n) f =
          MvPowerSeries.constantCoeff (profile S (2 ^ n) f) := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, profileCoeff]
        simp [index]
      rw [PowerSeries.coeff_mk, zero, operateRow_profile hs B _ prim, map_mul, ← zero,
        value _ (pow_ne_zero n two_ne_zero), map_pow, map_smul, PowerSeries.coeff_mk, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (rational_geometric _)

/-- **After Proposition 17.2**, for the functions: if the values `ω(2^e)` satisfy no eventual linear
recurrence, the series `∑_s ω(s) Θ_{0,1}(z^s)` is not of the
form `∑_Θ B_Θ(V) Θ` of Theorem 2.1: no finite set of primes `S`, finite list of seeds and rational operators
`B_Θ = N_Θ/D_Θ`, `D_Θ(0) = 1`, give it. Uses: none. -/
theorem series_not_action {ω : ℕ → ℕ} (h : ¬ Recurrent ω) (hs : PrimeSet S) {L : Labels}
    (B : L → RowRing S) (hB : ∀ j, RegularOperator S (B j)) :
    Dyadic.lambert (fun s => (ω s : K)) ≠ action hs B := by
  intro eq
  refine h (recurrent_of_rational ?_)
  let c : Series := PowerSeries.mk fun n => PowerSeries.coeff (2 ^ n) (Dyadic.lambert fun s => (ω s : K))
  have rat : c ∈ rational := by
    have e : c = ∑ j : L, PowerSeries.mk fun n =>
        PowerSeries.coeff (2 ^ n) (operateRow hs (B j) (basisSeed j.val)) := by
      refine PowerSeries.ext fun n => ?_
      rw [PowerSeries.coeff_mk, eq, action, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_mk]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => dyadic_term hs (hB j) j.val
  have sum (n : ℕ) : PowerSeries.coeff n c = ∑ k ∈ range (n + 1), (ω (2 ^ k) : K) := by
    rw [PowerSeries.coeff_mk, Dyadic.coeff_lambert, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    rfl
  have diff : dyadicSeries ω = ((1 - Polynomial.X : Polynomial K) : Series) * c := by
    refine PowerSeries.ext fun n => ?_
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul, map_sub, dyadicSeries,
      PowerSeries.coeff_mk]
    cases n with
    | zero => rw [sum, PowerSeries.coeff_zero_X_mul, sub_zero, Finset.sum_range_one]
    | succ n => rw [PowerSeries.coeff_succ_X_mul, sum, sum, Finset.sum_range_succ _ (n + 1), add_sub_cancel_left]
  rw [diff]
  exact rational_mul (rational_polynomial _) rat

end Axis

/-- **Proposition 17.2 (`bandfailure`) with its last sentence, for the same weights**: integer weights on the
powers of two, `ω_i(s) ≤ log(s + 2)`, whose functions are algebraically independent over `K(z)` and take
values `x, y, xy` at `1/b` with `x, y` algebraically independent, and that lie outside the rational operators
of Theorem 2.1: no `∑_s ω_i(s) V_s` is a rational operator, and no `∑_s ω_i(s) Θ_{0,1}(z^s)` is
`∑_Θ B_Θ(V) Θ` with rational `B_Θ`. Uses: none. -/
theorem bandfailure_outside (b : ℕ) (hb : 2 ≤ b) :
    ∃ ω : Fin 3 → ℕ → ℕ, (∀ i s, ω i s ≠ 0 → ∃ e, s = 2 ^ e) ∧
      (∀ i s, (ω i s : ℝ) ≤ Real.log (s + 2)) ∧
      (letI : Algebra (FractionRing (Polynomial K)) (LaurentSeries K) :=
          I4Base.CoeffExtension.rationalLaurent.toAlgebra;
        AlgebraicIndependent (FractionRing (Polynomial K)) fun i =>
          HahnSeries.ofPowerSeries ℤ K (Dyadic.lambert fun s => (ω i s : K))) ∧
      (∃ x y : ℂ, (∀ i, Absolute embed (embed (b : K)⁻¹) (Dyadic.lambert fun s => (ω i s : K))
          (![x, y, x * y] i)) ∧ AlgebraicIndependent K ![x, y]) ∧
      (∀ i, ¬ Recurrent (ω i)) ∧
      (∀ (i : Fin 3) (S : Alphabet), 2 ∈ S → ¬ RegularOperator S fun e => (ω i (index S e) : K)) ∧
      ∀ (i : Fin 3) (S : Alphabet) (hs : PrimeSet S) (L : Labels) (B : L → RowRing S),
        (∀ j, RegularOperator S (B j)) → Dyadic.lambert (fun s => (ω i s : K)) ≠ action hs B := by
  obtain ⟨ω, h1, h2, h3, h4, -, -, -, h5, -⟩ := bandfailure_weights b hb
  exact ⟨ω, h1, h2, h3, h4, h5, fun i _ two => row_not_rational (h5 i) two,
    fun i _ hs _ B hB => series_not_action (h5 i) hs B hB⟩

end CandidateI.Printed.SparseBands
