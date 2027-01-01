import CandidateI.SmoothLambert
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.NumberTheory.SmoothNumbers

/-!
# Corollary `smoothlambert` of Article I-R9 in its printed (Lambert) form

`T_S(z) = Σ_{d ∈ M_S} z^d/(1-z^d)` with `M_S = Nat.factoredNumbers S` (the positive integers
with all prime factors in `S`). This module proves the printed identity with the weighted series
`TS S z = Σ_{n ≥ 1} (Π_{p ∈ S} (1 + ν_p(n))) z^n` of `CandidateI.SmoothLambert`:

* `card_smooth_divisors`: for `n ≠ 0`, `#{d ∣ n : d ∈ M_S} = Π_{p ∈ S} (1 + ν_p(n))`;
* `hasSum_lambert`: for `‖z‖ < 1`, `Σ_{d ∈ M_S} z^d/(1-z^d)` converges to `TS S z`;
* `smoothlambert_printed`: Corollary `smoothlambert` with the Lambert sums;
* `smoothlambert_half`: the instance `α = 1/2`, the real numbers `Σ_{d ∈ M_S} 1/(2^d-1)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open ArticleI I4Base I4Base.Valuation
open scoped Classical

namespace CandidateI.LambertForm
noncomputable section

open CandidateI.SmoothLambert

/-- For `n ≠ 0`, the number of divisors of `n` with all prime factors in `S` is
`Π_{p ∈ S} (1 + ν_p(n))`. -/
theorem card_smooth_divisors (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter (· ∈ Nat.factoredNumbers S)).card = ∏ p ∈ S, (1 + n.factorization p) := by
  set f : ℕ →₀ ℕ := n.factorization.filter (· ∈ S) with hf
  have fapp (p : ℕ) : f p = if p ∈ S then n.factorization p else 0 := by
    rw [hf, Finsupp.filter_apply]
  have hle : f ≤ n.factorization := fun p => by
    rw [fapp]
    split_ifs <;> simp
  set m := f.prod (· ^ ·) with hm
  have fm : m.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hle
  have m0 : m ≠ 0 := by
    intro h
    have f0 : f = 0 := by rw [← fm, h, Nat.factorization_zero]
    rw [hm, f0, Finsupp.prod_zero_index] at h
    exact one_ne_zero h
  have memList (d p : ℕ) : p ∈ d.primeFactorsList ↔ d.factorization p ≠ 0 := by
    rw [← Nat.mem_primeFactors_iff_mem_primeFactorsList, ← Nat.support_factorization,
      Finsupp.mem_support_iff]
  have key : n.divisors.filter (· ∈ Nat.factoredNumbers S) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_factoredNumbers]
    constructor
    · rintro ⟨⟨hd, -⟩, d0, hS⟩
      refine ⟨(Nat.factorization_le_iff_dvd d0 m0).mp fun p => ?_, m0⟩
      rw [fm, fapp]
      split_ifs with hp
      · exact (Nat.factorization_le_iff_dvd d0 hn).mpr hd p
      · by_contra h
        exact hp (hS p ((memList d p).mpr (by omega)))
    · rintro ⟨hd, -⟩
      have d0 : d ≠ 0 := by
        rintro rfl
        exact m0 (Nat.eq_zero_of_zero_dvd hd)
      have hdm := (Nat.factorization_le_iff_dvd d0 m0).mpr hd
      rw [fm] at hdm
      refine ⟨⟨(Nat.factorization_le_iff_dvd d0 hn).mp (hdm.trans hle), hn⟩, d0, fun p hp => ?_⟩
      by_contra hpS
      have h1 := hdm p
      rw [fapp] at h1
      simp only [hpS, ite_false] at h1
      exact (memList d p).mp hp (by omega)
  rw [key, Nat.card_divisors m0, ← Nat.support_factorization, fm]
  have sub : f.support ⊆ S := fun p hp => by
    by_contra hpS
    exact (Finsupp.mem_support_iff.mp hp) (by rw [fapp]; simp [hpS])
  rw [← Finset.prod_subset sub]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [fapp]
    simp [sub hp, add_comm]
  · intro p hpS hp
    have h0 : f p = 0 := by
      by_contra h
      exact hp (Finsupp.mem_support_iff.mpr h)
    rw [fapp] at h0
    simp only [hpS, ite_true] at h0
    simp [h0]

/-- `Σ_{k ≥ 1} w^k = w/(1-w)` for `‖w‖ < 1`, over the positive integers. -/
theorem geom_tail {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ+ => w ^ (k : ℕ)) (w / (1 - w)) := by
  have h1 : HasSum (fun n : ℕ => w ^ (n + 1)) (w / (1 - w)) := by
    have h := (hasSum_geometric_of_norm_lt_one hw).mul_left w
    rw [← div_eq_mul_inv] at h
    convert h using 1
    funext n
    rw [pow_succ']
  have h2 : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else w ^ n) (w / (1 - w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h1
  have hf : ∀ x ∉ Set.range (fun k : ℕ+ => (k : ℕ)),
      (fun n : ℕ => if n = 0 then (0 : ℂ) else w ^ n) x = 0 := by
    intro x hx
    have x0 : x = 0 := by
      by_contra h
      exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
    simp [x0]
  have h3 := (PNat.coe_injective.hasSum_iff hf).mpr h2
  convert h3 using 1
  funext k
  simp [PNat.ne_zero]

/-- Indicator of `M_S`. -/
def smoothInd (S : Finset ℕ) (d : ℕ) : ℂ := if d ∈ Nat.factoredNumbers S then 1 else 0

/-- The double series `Σ_{d ∈ M_S} Σ_{k ≥ 1} z^{dk}`, indexed by pairs of positive integers. -/
def lambertPair (S : Finset ℕ) (z : ℂ) (c : ℕ+ × ℕ+) : ℂ :=
  smoothInd S c.1 * z ^ ((c.1 : ℕ) * c.2)

/-- **The printed identity**: for `‖z‖ < 1`, `Σ_{d ∈ M_S} z^d/(1-z^d) = TS S z`
(`= Σ_{n ≥ 1} (Π_{p ∈ S} (1 + ν_p(n))) z^n`). -/
theorem hasSum_lambert (S : Finset ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun d : ℕ => if d ∈ Nat.factoredNumbers S then z ^ d / (1 - z ^ d) else 0)
      (TS S z) := by
  have ha (d : ℕ) : ‖smoothInd S d‖ ≤ 1 := by
    rw [smoothInd]
    split_ifs <;> simp
  have hg : Summable (lambertPair S z) := by
    refine Summable.of_norm_bounded
      (summable_prod_mul_pow 0 (r := ‖z‖) (by simpa using hz)) fun c => ?_
    simp only [lambertPair, norm_mul, norm_pow, pow_zero, one_mul]
    exact mul_le_of_le_one_left (by positivity) (ha _)
  set V := ∑' c, lambertPair S z c with hVdef
  -- the weighted side
  have h1 : HasSum (lambertPair S z ∘ sigmaAntidiagonalEquivProd) V :=
    (sigmaAntidiagonalEquivProd.hasSum_iff).mpr hg.hasSum
  have h2 := h1.sigma (fun n => hasSum_fintype _)
  have term (n : ℕ+) :
      (∑ x : (n : ℕ).divisorsAntidiagonal, (lambertPair S z ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩)
        = (∏ p ∈ S, (1 + ((n : ℕ).factorization p : ℂ))) * z ^ (n : ℕ) := by
    have e1 : (∑ x : (n : ℕ).divisorsAntidiagonal,
        (lambertPair S z ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩) =
          ∑ x ∈ (n : ℕ).divisorsAntidiagonal, smoothInd S x.1 * z ^ (n : ℕ) := by
      calc (∑ x : (n : ℕ).divisorsAntidiagonal,
            (lambertPair S z ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩)
          = ∑ x : (n : ℕ).divisorsAntidiagonal,
              (fun p : ℕ × ℕ => smoothInd S p.1 * z ^ (n : ℕ)) x.1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hx := (Nat.mem_divisorsAntidiagonal.mp x.2).1
            show smoothInd S x.1.1 * z ^ (x.1.1 * x.1.2) = smoothInd S x.1.1 * z ^ (n : ℕ)
            rw [hx]
        _ = ∑ x ∈ (n : ℕ).divisorsAntidiagonal, smoothInd S x.1 * z ^ (n : ℕ) :=
            Finset.sum_coe_sort ((n : ℕ).divisorsAntidiagonal)
              (fun p : ℕ × ℕ => smoothInd S p.1 * z ^ (n : ℕ))
    have hsum : ∑ i ∈ (n : ℕ).divisorsAntidiagonal, smoothInd S i.1 =
        ∑ i ∈ (n : ℕ).divisors, smoothInd S i :=
      Nat.sum_divisorsAntidiagonal (fun x _ => smoothInd S x)
    have hcard : ∑ i ∈ (n : ℕ).divisors, smoothInd S i =
        ∏ p ∈ S, (1 + ((n : ℕ).factorization p : ℂ)) := by
      simp only [smoothInd]
      rw [Finset.sum_boole]
      exact_mod_cast card_smooth_divisors S n.ne_zero
    rw [e1, ← Finset.sum_mul, hsum, hcard]
  have h3 : HasSum (fun n : ℕ+ =>
      (∏ p ∈ S, (1 + ((n : ℕ).factorization p : ℂ))) * z ^ (n : ℕ)) V := by
    convert h2 using 1
    funext n
    exact (term n).symm
  have hTS : HasSum (fun n : ℕ =>
      if n = 0 then 0 else (∏ p ∈ S, (1 + (n.factorization p : ℂ))) * z ^ n) V := by
    rw [← PNat.coe_injective.hasSum_iff]
    · convert h3 using 1
      funext n
      simp [PNat.ne_zero]
    · intro x hx
      have x0 : x = 0 := by
        by_contra h
        exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
      simp [x0]
  have hV : TS S z = V := hTS.tsum_eq
  -- the Lambert side
  have fib (d : ℕ+) : HasSum (fun k : ℕ+ => lambertPair S z (d, k))
      (smoothInd S d * (z ^ (d : ℕ) / (1 - z ^ (d : ℕ)))) := by
    have hw : ‖z ^ (d : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz d.ne_zero
    have h := (geom_tail hw).mul_left (smoothInd S d)
    convert h using 1
    funext k
    show smoothInd S d * z ^ ((d : ℕ) * k) = smoothInd S d * (z ^ (d : ℕ)) ^ (k : ℕ)
    rw [pow_mul]
  have h4 : HasSum (fun d : ℕ+ => smoothInd S d * (z ^ (d : ℕ) / (1 - z ^ (d : ℕ)))) V :=
    hg.hasSum.prod_fiberwise fib
  rw [hV, ← PNat.coe_injective.hasSum_iff]
  · convert h4 using 1
    funext d
    simp only [Function.comp_apply, smoothInd]
    split_ifs <;> ring
  · intro x hx
    have x0 : x = 0 := by
      by_contra h
      exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
    rw [x0, ite_eq_right fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl]

/-- The printed Lambert sum `T_S(z) = Σ_{d ∈ M_S} z^d/(1-z^d)`. -/
def lambertTS (S : Finset ℕ) (z : ℂ) : ℂ :=
  ∑' d : ℕ, if d ∈ Nat.factoredNumbers S then z ^ d / (1 - z ^ d) else 0

theorem lambertTS_eq (S : Finset ℕ) {z : ℂ} (hz : ‖z‖ < 1) : lambertTS S z = TS S z :=
  (hasSum_lambert S hz).tsum_eq

/-- **Corollary `smoothlambert`, printed form**: for `α ∈ K` with `0 < |α| < 1` in the complex
embedding, the Lambert sums `Σ_{d ∈ M_S} α^d/(1-α^d)`, `S` over all nonempty finite sets of
primes, are algebraically independent over `K`. -/
theorem smoothlambert_printed {α : K} (ha : InDisc α) :
    AlgebraicIndependent K
      (fun S : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} => lambertTS S.val (embed α)) := by
  have e : (fun S : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} =>
      lambertTS S.val (embed α)) = fun S => TS S.val (embed α) :=
    funext fun S => lambertTS_eq S.val ha.2
  rw [e]
  exact smoothlambert_all ha

theorem embed_half : embed (1 / 2 : K) = (1 / 2 : ℂ) := by
  rw [map_div₀, map_one, map_ofNat]

theorem inDisc_half : InDisc (1 / 2 : K) := by
  refine ⟨by norm_num, ?_⟩
  rw [embed_half]
  norm_num

theorem half_term {d : ℕ} (d0 : d ≠ 0) :
    (((1 / ((2 : ℝ) ^ d - 1) : ℝ)) : ℂ) = (1 / 2 : ℂ) ^ d / (1 - (1 / 2 : ℂ) ^ d) := by
  have h2 : (2 : ℂ) ^ d - 1 ≠ 0 := by
    have hle : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr d0)
    have hne : (2 : ℕ) ^ d ≠ 1 := (lt_of_lt_of_le one_lt_two hle).ne'
    have hc : (2 : ℂ) ^ d = ((2 ^ d : ℕ) : ℂ) := by push_cast; ring
    rw [hc, sub_ne_zero, ← Nat.cast_one, Ne, Nat.cast_inj]
    exact hne
  push_cast
  rw [one_div_pow]
  field_simp

/-- **Corollary `smoothlambert`, instance `α = 1/2`**: the real numbers
`Σ_{d ∈ M_S} 1/(2^d - 1)`, `S` over all nonempty finite sets of primes, are (as complex numbers)
algebraically independent over `K`. -/
theorem smoothlambert_half :
    AlgebraicIndependent K (fun S : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} =>
      ((∑' d : ℕ, if d ∈ Nat.factoredNumbers S.val then 1 / ((2 : ℝ) ^ d - 1) else 0 : ℝ) : ℂ)) := by
  have e : (fun S : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} =>
      ((∑' d : ℕ, if d ∈ Nat.factoredNumbers S.val then 1 / ((2 : ℝ) ^ d - 1) else 0 : ℝ) : ℂ)) =
      fun S => lambertTS S.val (embed (1 / 2 : K)) := by
    funext S
    rw [lambertTS, Complex.ofReal_tsum, embed_half]
    refine tsum_congr fun d => ?_
    split_ifs with h
    · exact half_term (Nat.ne_zero_of_mem_factoredNumbers h)
    · simp
  rw [e]
  exact smoothlambert_printed inDisc_half

end

end CandidateI.LambertForm
