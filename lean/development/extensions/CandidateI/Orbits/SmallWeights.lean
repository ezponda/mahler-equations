import ArticleOne.I4DescensoLambertEval
import CandidateI.Orbits.DyadicSeries
import CandidateI.Orbits.SparseNumbers

/-!
# Proposition 17.2 of Article I (Small weights and a new relation at a point)

Printed statement (label `bandfailure`): for every integer `b ≥ 2` there are three nonnegative integer weights
on powers of two with `ω_i(s) ≤ log(s+2)` such that the three Lambert series
`F_i(z) = ∑_s ω_i(s) Θ_{0,1}(z^s)` are algebraically independent over `K(z)`, yet their values at `1/b` are
`x, y, xy` with `x, y` algebraically independent over `K`.

* `bandfailure`: the statement.
* `relations_eq`: the remark in the proof that the ideal of relations of the three values is `(Z - XY)`.
-/

set_option autoImplicit false
open ArticleI Finset PowerSeries I4Contacto
open scoped Classical

namespace CandidateI.Orbits.SmallWeights
noncomputable section
open SparseNumbers

variable (b : ℕ)

/-- The three weights at `Q_j = 2^(exp j)`. -/
def values : Fin 3 → ℕ → ℕ := ![weight b 0, weight b 1, fun j => num b (j + 1)]

theorem values_le (i : Fin 3) (j : ℕ) : 2 * values b i j ≤ exp b j := by
  fin_cases i
  · exact weight_bound 0 j
  · exact weight_bound 1 j
  · have h := weight_le b j
    change 2 * num b (j + 1) ≤ _
    omega

theorem powers_injective : Function.Injective fun j => 2 ^ exp b j :=
  (Nat.pow_right_injective le_rfl).comp (exp_strictMono b).injective

/-- The three weights as functions on the integers: zero outside the powers `Q_j`. -/
def weights (i : Fin 3) : ℕ → ℕ := Function.extend (fun j => 2 ^ exp b j) (values b i) 0

theorem weights_apply (i : Fin 3) (j : ℕ) : weights b i (2 ^ exp b j) = values b i j :=
  (powers_injective b).extend_apply _ _ j

theorem weights_of_not (i : Fin 3) {s : ℕ} (h : ¬ ∃ j, 2 ^ exp b j = s) : weights b i s = 0 :=
  Function.extend_apply' _ _ _ h

theorem weights_support (i : Fin 3) {s : ℕ} (h : weights b i s ≠ 0) : ∃ e, s = 2 ^ e := by
  by_contra! all
  exact h (weights_of_not b i fun ⟨j, hj⟩ => all _ hj.symm)

theorem weights_log (i : Fin 3) (s : ℕ) : (weights b i s : ℝ) ≤ Real.log (s + 2) := by
  by_cases h : ∃ j, 2 ^ exp b j = s
  · obtain ⟨j, rfl⟩ := h
    rw [weights_apply]
    exact weight_le_log (values_le b i j)
  · rw [weights_of_not b i h, Nat.cast_zero]
    exact Real.log_nonneg (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith)

theorem weights_growth (i : Fin 3) :
    I4Descenso.Lambert.PolynomialGrowth fun s => (weights b i s : ℤ) := by
  refine ⟨1, 1, fun s => ?_⟩
  rw [Int.natAbs_natCast, one_mul, pow_one]
  have h : (weights b i s : ℝ) ≤ s + 2 :=
    (weights_log b i s).trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
  exact_mod_cast h

/-- The three series. -/
def series (i : Fin 3) : Series := Dyadic.lambert fun s => (weights b i s : K)

/-- The values at `1/b`. -/
def value : Fin 3 → ℝ := ![limit b 0, limit b 1, limit b 0 * limit b 1]

section Values
variable {b} (hb : 2 ≤ b)
include hb

theorem hasSum_values (i : Fin 3) : HasSum (fun j => (values b i j : ℝ) / mod b j) (value b i) := by
  fin_cases i
  · exact (summable hb (c := values b 0) fun j => by have := values_le b 0 j; omega).hasSum
  · exact (summable hb (c := values b 1) fun j => by have := values_le b 1 j; omega).hasSum
  · exact product_limit hb

theorem point_lt : ‖(b : ℝ)⁻¹‖ < 1 := by
  have h : (1 : ℝ) < b := by exact_mod_cast hb
  rw [norm_inv, Real.norm_of_nonneg (by linarith)]
  exact inv_lt_one_of_one_lt₀ h

theorem lambert_term (i : Fin 3) (j : ℕ) :
    I4Descenso.Lambert.term (b : ℝ)⁻¹ (fun s => (weights b i s : ℤ)) (2 ^ exp b j) =
      (values b i j : ℝ) / mod b j := by
  have h : (1 : ℝ) < b := by exact_mod_cast hb
  have p : (1 : ℝ) < (b : ℝ) ^ 2 ^ exp b j := one_lt_pow₀ h (pow_pos two_pos _).ne'
  have m : (mod b j : ℝ) = (b : ℝ) ^ 2 ^ exp b j - 1 := by
    rw [mod, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    rfl
  have ne : (b : ℝ) ^ 2 ^ exp b j - 1 ≠ 0 := by linarith
  have ne' : (b : ℝ) ^ 2 ^ exp b j ≠ 0 := by linarith
  rw [I4Descenso.Lambert.term, weights_apply, m, inv_pow, Int.cast_natCast]
  field_simp

theorem tsum_term (i : Fin 3) :
    ∑' s, I4Descenso.Lambert.term (b : ℝ)⁻¹ (fun s => (weights b i s : ℤ)) s = value b i := by
  rw [← (powers_injective b).tsum_eq, ← (hasSum_values hb i).tsum_eq]
  · exact tsum_congr fun j => lambert_term hb i j
  · intro s hs
    by_contra h
    refine hs ?_
    rw [I4Descenso.Lambert.term, weights_of_not b i h, Nat.cast_zero, Int.cast_zero, zero_mul]

/-- The series take the values `x`, `y`, `x y` at `1/b`. -/
theorem absolute_value (i : Fin 3) :
    Absolute embed (embed (b : K)⁻¹) (series b i) ((value b i : ℝ) : ℂ) := by
  have pairs := I4Descenso.Lambert.summablePairs (point_lt hb) (weights_growth b i)
  have sum := (I4Descenso.Fib.sumOverDivisorsOfSummable (x := (b : ℝ)⁻¹)
    (fun s _ => ((weights b i s : ℤ) : ℝ)) pairs).trans
      ((I4Descenso.Lambert.termSum_eq_pairs (point_lt hb) _).trans (tsum_term hb i))
  have conv : Summable fun n : ℕ => (∑ s ∈ n.divisors, ((weights b i s : ℤ) : ℝ)) * (b : ℝ)⁻¹ ^ n := by
    have dom : Summable fun n : ℕ => ((n : ℝ) + 2) ^ 2 * (b : ℝ)⁻¹ ^ n := by
      have h (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k (point_lt hb)
      refine (((h 2).add ((h 1).mul_left 4)).add ((h 0).mul_left 4)).congr fun n => ?_
      ring
    have b0 : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) dom
    · exact mul_nonneg (Finset.sum_nonneg fun s _ => by positivity) (pow_nonneg b0 n)
    · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg b0 n)
      have bound (s : ℕ) (hs : s ∈ n.divisors) : ((weights b i s : ℤ) : ℝ) ≤ (n : ℝ) + 2 := by
        have l : (weights b i s : ℝ) ≤ s + 2 :=
          (weights_log b i s).trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
        have d : (s : ℝ) ≤ n := by exact_mod_cast Nat.divisor_le hs
        rw [Int.cast_natCast]
        linarith
      refine (Finset.sum_le_card_nsmul _ _ _ bound).trans ?_
      rw [nsmul_eq_mul, sq]
      have c : (n.divisors.card : ℝ) ≤ (n : ℝ) + 2 := by
        have := Nat.card_divisors_le_self n
        have : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast this
        linarith
      exact mul_le_mul_of_nonneg_right c (by positivity)
  have real : HasSum (fun n : ℕ => (∑ s ∈ n.divisors, ((weights b i s : ℤ) : ℝ)) * (b : ℝ)⁻¹ ^ n)
      (value b i) := sum ▸ conv.hasSum
  have complex : HasSum (placeTerm embed (embed (b : K)⁻¹) (series b i)) ((value b i : ℝ) : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr real).congr_fun fun n => ?_
    rw [placeTerm, series, Dyadic.coeff_lambert, map_sum, map_inv₀, map_natCast]
    push_cast
    rfl
  exact ⟨complex, summable_norm_iff.mpr complex.summable⟩

theorem independent_complex :
    AlgebraicIndependent K fun i : Fin 2 => ((limit b i : ℝ) : ℂ) := by
  have : Algebra.IsAlgebraic ℤ K := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := K)).mpr
    inferInstance
  have h : AlgebraicIndependent ℤ fun i : Fin 2 => ((limit b i : ℝ) : ℂ) :=
    (SparseNumbers.independent hb).map' (f := Complex.ofRealHom.toIntAlgHom) Complex.ofReal_injective
  exact h.extendScalars K

/-- The three functions are algebraically independent over `K(z)`. -/
theorem independent_functions :
    letI : Algebra Dyadic.Rational (LaurentSeries K) := I4Base.CoeffExtension.rationalLaurent.toAlgebra
    AlgebraicIndependent Dyadic.Rational fun i => HahnSeries.ofPowerSeries ℤ K (series b i) := by
  let _ : Algebra Dyadic.Rational (LaurentSeries K) := I4Base.CoeffExtension.rationalLaurent.toAlgebra
  by_contra dep
  obtain ⟨c, ne, v, hv⟩ := Dyadic.exists_combination (fun i s => (weights b i s : K))
    (fun i s h => weights_support b i fun z => h (by rw [z, Nat.cast_zero])) dep
  have abs : Absolute embed (embed (b : K)⁻¹) (∑ i, c i • series b i)
      (∑ i, embed (c i) * ((value b i : ℝ) : ℂ)) := by
    have s : HasSum (placeTerm embed (embed (b : K)⁻¹) (∑ i, c i • series b i))
        (∑ i, embed (c i) * ((value b i : ℝ) : ℂ)) := by
      refine (hasSum_sum fun i _ => (absolute_value hb i).1.mul_left (embed (c i))).congr_fun fun n => ?_
      simp only [placeTerm, map_sum, map_smul, smul_eq_mul, map_mul, Finset.sum_mul, mul_assoc]
    exact ⟨s, summable_norm_iff.mpr s.summable⟩
  obtain ⟨a, ha⟩ := Dyadic.rational_value embed hv abs
  let P : MvPolynomial (Fin 2) K := MvPolynomial.C (c 0) * MvPolynomial.X 0 +
    MvPolynomial.C (c 1) * MvPolynomial.X 1 + MvPolynomial.C (c 2) * (MvPolynomial.X 0 * MvPolynomial.X 1) -
      MvPolynomial.C a
  have zero : MvPolynomial.aeval (fun i : Fin 2 => ((limit b i : ℝ) : ℂ)) P = 0 := by
    have e : embed (c 0) * ((limit b 0 : ℝ) : ℂ) + embed (c 1) * ((limit b 1 : ℝ) : ℂ) +
        embed (c 2) * (((limit b 0 : ℝ) : ℂ) * ((limit b 1 : ℝ) : ℂ)) = embed a := by
      rw [← ha, Fin.sum_univ_three]
      simp [value]
    simp only [P, map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    exact sub_eq_zero.mpr e
  have P0 : P = 0 := algebraicIndependent_iff.mp (independent_complex hb) P zero
  have at' (u v : K) : c 0 * u + c 1 * v + c 2 * (u * v) - a = 0 := by
    have h := congrArg (MvPolynomial.eval ![u, v]) P0
    simpa [P] using h
  have a0 : a = 0 := by simpa using at' 0 0
  have c0 : c 0 = 0 := by simpa [a0] using at' 1 0
  have c1 : c 1 = 0 := by simpa [a0] using at' 0 1
  have c2 : c 2 = 0 := by simpa [a0, c0, c1] using at' 1 1
  exact ne (funext fun i => by fin_cases i <;> assumption)

end Values

/-- **Proposition 17.2** (Small weights and a new relation at a point; label `bandfailure`). For every integer
`b ≥ 2` there are three weights with values in `ℕ`, supported on powers of two and with
`ω_i(s) ≤ log(s + 2)`, such that the series `F_i = ∑_s ω_i(s) Θ_{0,1}(z^s)` are algebraically independent over
`K(z)` and their values at `1/b` are `x`, `y`, `x y` with `x`, `y` algebraically independent over `K`.
`Dyadic.lambert ω` is the series with coefficients `∑_{s ∣ n} ω(s)`, `n ≥ 1`; `Absolute` says that the series
converges absolutely with the given sum. -/
theorem bandfailure (b : ℕ) (hb : 2 ≤ b) :
    ∃ ω : Fin 3 → ℕ → ℕ, (∀ i s, ω i s ≠ 0 → ∃ e, s = 2 ^ e) ∧
      (∀ i s, (ω i s : ℝ) ≤ Real.log (s + 2)) ∧
      (letI : Algebra (FractionRing (Polynomial K)) (LaurentSeries K) :=
          I4Base.CoeffExtension.rationalLaurent.toAlgebra;
        AlgebraicIndependent (FractionRing (Polynomial K)) fun i =>
          HahnSeries.ofPowerSeries ℤ K (Dyadic.lambert fun s => (ω i s : K))) ∧
      ∃ x y : ℂ, (∀ i, Absolute embed (embed (b : K)⁻¹) (Dyadic.lambert fun s => (ω i s : K))
          (![x, y, x * y] i)) ∧ AlgebraicIndependent K ![x, y] := by
  refine ⟨weights b, fun i s h => weights_support b i h, weights_log b, independent_functions hb,
    ((limit b 0 : ℝ) : ℂ), ((limit b 1 : ℝ) : ℂ), fun i => ?_, ?_⟩
  · have h := absolute_value hb i
    have e : ((value b i : ℝ) : ℂ) = ![((limit b 0 : ℝ) : ℂ), ((limit b 1 : ℝ) : ℂ),
        ((limit b 0 : ℝ) : ℂ) * ((limit b 1 : ℝ) : ℂ)] i := by
      fin_cases i <;> simp [value]
    rwa [e] at h
  · have h := independent_complex hb
    have e : (fun i : Fin 2 => ((limit b i : ℝ) : ℂ)) = ![((limit b 0 : ℝ) : ℂ), ((limit b 1 : ℝ) : ℂ)] := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at h

/-- For algebraically independent `x`, `y` the ideal of relations of `x, y, x y` is generated by `Z - X Y`. -/
theorem relations_eq {x y : ℂ} (h : AlgebraicIndependent K ![x, y]) :
    RingHom.ker (MvPolynomial.aeval ![x, y, x * y] : MvPolynomial (Fin 3) K →ₐ[K] ℂ).toRingHom =
      Ideal.span {(MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) K)} := by
  set I : Ideal (MvPolynomial (Fin 3) K) :=
    Ideal.span {(MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1)} with hI
  apply le_antisymm
  · -- replace `Z` by `X Y`
    let r : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
    let u : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 3) K :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have same (P : MvPolynomial (Fin 3) K) :
        (Ideal.Quotient.mkₐ K I) (u (r P)) = Ideal.Quotient.mkₐ K I P := by
      have e : ((Ideal.Quotient.mkₐ K I).comp u).comp r = Ideal.Quotient.mkₐ K I := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp [r, u]
        · simp [r, u]
        · have d : Ideal.Quotient.mkₐ K I (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [map_sub, sub_eq_zero] at d
          simpa [r, u] using d.symm
      exact DFunLike.congr_fun e P
    have value (P : MvPolynomial (Fin 3) K) :
        MvPolynomial.aeval ![x, y] (r P) = MvPolynomial.aeval ![x, y, x * y] P := by
      have e : (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] ℂ).comp r =
          MvPolynomial.aeval ![x, y, x * y] := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [r]
      exact DFunLike.congr_fun e P
    intro P hP
    have hP' : MvPolynomial.aeval ![x, y, x * y] P = 0 := hP
    have r0 : r P = 0 := algebraicIndependent_iff.mp h _ ((value P).trans hP')
    have q := same P
    rw [r0, map_zero, map_zero] at q
    exact Ideal.Quotient.eq_zero_iff_mem.mp q.symm
  · rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    change MvPolynomial.aeval ![x, y, x * y] _ = 0
    simp

end
end CandidateI.Orbits.SmallWeights
