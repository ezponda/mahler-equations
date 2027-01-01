import RationalProjectiveHeight
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! Identification of the normalized finite places of the rational
number field used by the effective Subspace Theorem. -/
namespace ArticleI.Manuscript
open NumberField IsDedekindDomain

noncomputable def rationalPrimeIdeal (p : ℕ) (hp : p.Prime) :
    HeightOneSpectrum (𝓞 ℚ) := by
  let a : 𝓞 ℚ := p
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have pa : Prime a := by
    apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
    simpa [a] using Nat.prime_iff_prime_int.mp hp
  exact ⟨Ideal.span {a}, (Ideal.span_singleton_prime ha).mpr pa,
    (Submodule.span_singleton_eq_bot.not.mpr ha)⟩

noncomputable def rationalPrimePlace (p : ℕ) (hp : p.Prime) : FinitePlace ℚ :=
  FinitePlace.mk (rationalPrimeIdeal p hp)

private theorem rationalPrimePlace_nat_of_not_dvd {p : ℕ} (hp : p.Prime)
    {m : ℕ} (h : ¬ p ∣ m) : rationalPrimePlace p hp (m : ℚ) = 1 := by
  have coe : algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) = (m : ℚ) := map_natCast _ _
  rw [← coe, rationalPrimePlace, FinitePlace.mk_apply, FinitePlace.norm_eq_one_iff_notMem]
  change (m : 𝓞 ℚ) ∉ Ideal.span {(p : 𝓞 ℚ)}
  rw [Ideal.mem_span_singleton]
  intro dv
  have d : (p : ℤ) ∣ (m : ℤ) := by
    obtain ⟨k, hk⟩ := dv
    exact ⟨Rat.ringOfIntegersEquiv k, by simpa using congrArg Rat.ringOfIntegersEquiv hk⟩
  exact h (Int.natCast_dvd_natCast.mp d)

theorem rationalPrimePlace_at_prime {p : ℕ} (hp : p.Prime) :
    rationalPrimePlace p hp (p : ℚ) = (p : ℝ)⁻¹ := by
  have nonzero : (p : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have norm := FinitePlace.apply_mul_absNorm_pow_eq_one (rationalPrimePlace p hp) nonzero
  rw [rationalPrimePlace, FinitePlace.maximalIdeal_mk] at norm
  change rationalPrimePlace p hp (algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ)) *
    (↑((Ideal.span {(p : 𝓞 ℚ)}).absNorm) : ℝ) ^
      multiplicity (Ideal.span {(p : 𝓞 ℚ)}) (Ideal.span {(p : 𝓞 ℚ)}) = 1 at norm
  have finite : FiniteMultiplicity (Ideal.span {(p : 𝓞 ℚ)}) (Ideal.span {(p : 𝓞 ℚ)}) :=
    FiniteMultiplicity.of_prime_left (rationalPrimeIdeal p hp).prime (rationalPrimeIdeal p hp).ne_bot
  rw [multiplicity_self finite, pow_one, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    Module.finrank_self, pow_one, map_natCast] at norm
  apply (eq_div_iff (by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0)).mpr at norm
  simpa only [one_div] using norm

theorem rationalPrimePlace_apply {p : ℕ} (hp : p.Prime) (x : ℚ) :
    rationalPrimePlace p hp x = (padicNorm p x : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let v := rationalPrimePlace p hp
  let a := IsAbsoluteValue.toAbsoluteValue (padicNorm p)
  have readA (r : ℚ) : a r = padicNorm p r := rfl
  have readV (r : ℚ) : v.val r = v r := rfl
  change v.val x = (a x : ℝ)
  have np : v.val (p : ℚ) = (a (p : ℚ) : ℝ) := by
    simp [readA, readV, rationalPrimePlace_at_prime hp, v, padicNorm.padicNorm_p_of_prime]
  have natRead (m : ℕ) : v.val (m : ℚ) = (a (m : ℚ) : ℝ) := by
    by_cases zero : m = 0
    · simp [zero]
    obtain ⟨e, u, hu, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd zero p hp.ne_one
    rw [eq, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_mul, map_pow, np]
    rw [show v.val (u : ℚ) = 1 from rationalPrimePlace_nat_of_not_dvd hp hu,
      show a (u : ℚ) = 1 from (padicNorm.nat_eq_one_iff u).mpr hu]
    push_cast
    rfl
  have intRead (m : ℤ) : v.val (m : ℚ) = (a (m : ℚ) : ℝ) := by
    cases m with
    | ofNat m => simpa using natRead m
    | negSucc m =>
      have castNeg : ((Int.negSucc m : ℤ) : ℚ) = -((m + 1 : ℕ) : ℚ) := by
        push_cast
        ring
      rw [castNeg, AbsoluteValue.map_neg, AbsoluteValue.map_neg]
      exact natRead (m + 1)
  conv_lhs => rw [← Rat.num_div_den x]
  conv_rhs => rw [← Rat.num_div_den x]
  rw [map_div₀, map_div₀, intRead, natRead]
  push_cast
  rfl

theorem rationalPrimePlace_injective (S : Alphabet) (hs : PrimeSet S) :
    Function.Injective (fun p : S => rationalPrimePlace p.val (hs p.val p.property)) := by
  intro p q eq
  apply Subtype.ext
  by_contra ne
  have hp := hs p.val p.property
  have hq := hs q.val q.property
  have both := congrArg (fun v : FinitePlace ℚ => v (p.val : ℚ)) eq
  rw [rationalPrimePlace_at_prime hp, rationalPrimePlace_nat_of_not_dvd hq
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp d).symm)] at both
  have large : (1 : ℝ) < p.val := by exact_mod_cast hp.one_lt
  exact (ne_of_lt (inv_lt_one_of_one_lt₀ large)) both

end ArticleI.Manuscript
