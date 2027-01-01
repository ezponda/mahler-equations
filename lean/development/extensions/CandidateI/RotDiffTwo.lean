import CandidateI.Moved

/-!
# Lemma `rotdiff`(2) for one root of unity (Article I, Section `app:moved`)

Printed statement (applications.tex, Lemma `rotdiff`(2)): for finitely many distinct pairs
`(a, k)` and finitely many distinct roots of unity `η ≠ 1` of `p`-power order, the series
`D_{a,k,η}(z) = (θ^k F_a)(ηz) - (θ^k F_a)(z)` are linearly independent modulo `K(z)`.

This file proves the case of **one** root `η` (`rotdiff_two`), which is what the proof of
Corollary `movedpoints` uses: for distinct pairs `(a_i, k_i)` with `a_i ≥ 1` and
coefficients `c_i` not all zero, `Σ_i c_i D_{a_i,k_i,η}` is not rational. This is exactly
the hypothesis `hg` of `CandidateI.Moved.moved` (`moved_hg`).

Setting: any alphabet `S` of primes, `p ≠ q` in `S`, and any series `F_i` with
`F_i(0) = 0` and `(1 - Σ_{s ∈ S} V_s)^{a_i} F_i = z/(1-z)` (for `S = {2,3,5}` these are the
printed `F_{a_i}`; the equation determines `F_i`, but uniqueness is not needed).

Route (follows the printed outline, with a two-parameter evaluation instead of the
uniqueness of exponential-polynomial expansions):
* `coeff_F`: for `N` prime to every prime of `S`, `[z^{q^m N}] F_a = C(a+m, m)`
  (downward induction through `(1 - Σ V_s)^j F_a`, Pascal's rule).
* `coeff_D`: `[z^n] Σ c_i D_i = (η^n - 1) Σ_i c_i n^{k_i} [z^n] F_i`.
* `along_seedSpace`: if `g` is a finite sum of dilated seeds, there are `U, T, H` and a
  polynomial `R` with `[z^{q^{Uh} N}] g = R(q^{Uh} N)` for `h ≥ H`, `N > 0`, `N ≡ 1 (mod T)`
  (complete multiplicativity of the seed sequences; Euler's theorem for `χ(q)`).
* If `Σ c_i D_i` were rational it would be such a sum (`RotDiff.rotdiff_solution`,
  `rationalInFamily`). For fixed `h`, both sides are polynomials in `N` agreeing on an
  infinite progression: comparing the coefficient of `X^{k₀}` gives that
  `Σ_{k_i = k₀} c_i C(a_i + U h, a_i)` is constant in `h`. These are polynomials in `h` of
  the distinct degrees `a_i ≥ 1`, so all `c_i = 0` (`coeff_zero_of_degrees`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto
open scoped Classical

namespace CandidateI.RotDiffTwo
noncomputable section

variable {S : Alphabet}

/-- The right-hand side `z/(1-z)` of the equation of `F_a`. -/
def geom : Series := PowerSeries.mk fun n => if n = 0 then (0 : K) else 1

/-! ### Coefficients of `F_a` along `q^m N` -/

theorem applyOp_sum {ι' : Type} (t : Finset ι') (P : ι' → MvPolynomial S K) (f : Series) :
    applyOp S (∑ j ∈ t, P j) f = ∑ j ∈ t, applyOp S (P j) f := by
  induction t using Finset.induction_on with
  | empty => simp [opZero]
  | @insert a t ha ih => rw [sum_insert ha, sum_insert ha, opAdd, ih]

theorem coeff_V (d n : ℕ) (f : Series) :
    PowerSeries.coeff n (V d f) = if d ∣ n then PowerSeries.coeff (n / d) f else 0 := by
  rw [V, PowerSeries.coeff_mk]

theorem coeff_P (G : Series) (n : ℕ) :
    PowerSeries.coeff n (applyOp S (1 - ∑ s : S, C (1 : K) * X s) G) =
      PowerSeries.coeff n G -
        ∑ s : S, if s.val ∣ n then PowerSeries.coeff (n / s.val) G else 0 := by
  rw [opSub, opOne, applyOp_sum, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_one, one_mul, opVar, coeff_V]

theorem dvd_iff_of_coprime (hs : PrimeSet S) (q s : S) {m N : ℕ}
    (hN : ∀ s : S, ¬ s.val ∣ N) : s.val ∣ q.val ^ m * N ↔ s = q ∧ 0 < m := by
  have ps := hs _ s.property
  have pq := hs _ q.property
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul ps).1 h with h1 | h1
    · have e : s.val = q.val := (Nat.prime_dvd_prime_iff_eq ps pq).1 (ps.dvd_of_dvd_pow h1)
      refine ⟨Subtype.ext e, ?_⟩
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        rw [pow_zero] at h1
        exact absurd (Nat.dvd_one.1 h1) ps.one_lt.ne'
      · exact h0
    · exact absurd h1 (hN s)
  · rintro ⟨rfl, hm⟩
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hm.ne') _

theorem coeff_P_succ (hs : PrimeSet S) (q : S) {N : ℕ} (hN : ∀ s : S, ¬ s.val ∣ N)
    (G : Series) (m : ℕ) :
    PowerSeries.coeff (q.val ^ (m + 1) * N) (applyOp S (1 - ∑ s : S, C (1 : K) * X s) G) =
      PowerSeries.coeff (q.val ^ (m + 1) * N) G - PowerSeries.coeff (q.val ^ m * N) G := by
  rw [coeff_P, Finset.sum_eq_single q]
  · rw [ite_eq_left ((dvd_iff_of_coprime hs q q hN).2 ⟨rfl, m.succ_pos⟩), pow_succ', mul_assoc,
      Nat.mul_div_cancel_left _ (hs _ q.property).pos]
  · intro s _ hsq
    rw [ite_eq_right fun h => hsq ((dvd_iff_of_coprime hs q s hN).1 h).1]
  · simp

theorem coeff_P_zero {N : ℕ} (hN : ∀ s : S, ¬ s.val ∣ N) (G : Series) :
    PowerSeries.coeff N (applyOp S (1 - ∑ s : S, C (1 : K) * X s) G) =
      PowerSeries.coeff N G := by
  rw [coeff_P, Finset.sum_eq_zero, sub_zero]
  intro s _
  rw [ite_eq_right (hN s)]

/-- `[z^{q^m N}] F_a = C(a + m, m)` when `N > 0` is prime to every prime of `S`. -/
theorem coeff_F (hs : PrimeSet S) (q : S) (a : ℕ) {F : Series}
    (hz : PowerSeries.constantCoeff F = 0)
    (hF : applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a) F = geom) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ s : S, ¬ s.val ∣ N) (m : ℕ) :
    PowerSeries.coeff (q.val ^ m * N) F = ((a + m).choose m : K) := by
  set P := (1 - ∑ s : S, C (1 : K) * X s) with hP
  have step (j : ℕ) : applyOp S (P ^ (j + 1)) F = applyOp S P (applyOp S (P ^ j) F) := by
    rw [pow_succ', opMul hs _ _ hz]
  have main : ∀ t, t ≤ a → ∀ m, PowerSeries.coeff (q.val ^ m * N) (applyOp S (P ^ (a - t)) F) =
      ((t + m).choose m : K) := by
    intro t
    induction t with
    | zero =>
      intro _ m
      have hne : q.val ^ m * N ≠ 0 := (Nat.mul_pos (pow_pos (hs _ q.property).pos m) hN0).ne'
      rw [Nat.sub_zero, hF, geom, PowerSeries.coeff_mk, ite_eq_right hne]
      simp
    | succ t ih =>
      intro ht
      set G := applyOp S (P ^ (a - (t + 1))) F with hG
      have e : a - t = (a - (t + 1)) + 1 := by omega
      have hG1 : ∀ m, PowerSeries.coeff (q.val ^ m * N) (applyOp S P G) =
          ((t + m).choose m : K) := by
        intro m
        rw [hG, ← step, ← e]
        exact ih (by omega) m
      intro m
      induction m with
      | zero =>
        have h0 := hG1 0
        rw [pow_zero, one_mul] at h0 ⊢
        rw [coeff_P_zero hN] at h0
        rw [h0]
        simp
      | succ m ihm =>
        have h1 := hG1 (m + 1)
        rw [coeff_P_succ hs q hN] at h1
        have pas : (t + 1 + (m + 1)).choose (m + 1) =
            (t + (m + 1)).choose (m + 1) + (t + 1 + m).choose m := by
          rw [show t + 1 + (m + 1) = (t + 1 + m) + 1 by ring, Nat.choose_succ_succ',
            show t + (m + 1) = t + 1 + m by ring, add_comm]
        rw [pas, Nat.cast_add, ← ihm, ← h1, sub_add_cancel]
  have := main a le_rfl m
  rwa [Nat.sub_self, pow_zero, opOne] at this

/-- Coefficients of the combination of rotated differences. -/
theorem coeff_D {ι : Type} [Fintype ι] (η : K) (c : ι → K) (k : ι → ℕ) (F : ι → Series)
    (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale η (Moved.comb c k F) - Moved.comb c k F) =
      (η ^ n - 1) * ∑ i, c i * ((n : K) ^ k i * PowerSeries.coeff n (F i)) := by
  have h : PowerSeries.coeff n (Moved.comb c k F) =
      ∑ i, c i * ((n : K) ^ k i * PowerSeries.coeff n (F i)) := by
    rw [Moved.comb, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_smul, coeffEuler, eulerLet, smul_eq_mul]
  rw [map_sub, PowerSeries.coeff_rescale, h]
  ring

/-! ### Finite sums of dilated seeds along `q^{Uh} N` -/

/-- Along `n = q^{Uh} N` (`h ≥ H`, `N > 0`, `N ≡ 1 mod T`) the coefficients of `g` are the
values of one polynomial at `n`. -/
def Along (q : ℕ) (g : Series) : Prop :=
  ∃ U T H : ℕ, 0 < U ∧ 0 < T ∧ ∃ R : Polynomial K, ∀ h ≥ H, ∀ N : ℕ, 0 < N →
    N ≡ 1 [MOD T] →
      PowerSeries.coeff (q ^ (U * h) * N) g = R.eval ((q ^ (U * h) * N : ℕ) : K)

theorem along_mono {q : ℕ} {g : Series} {U T H : ℕ} {R : Polynomial K}
    (hR : ∀ h ≥ H, ∀ N : ℕ, 0 < N → N ≡ 1 [MOD T] →
      PowerSeries.coeff (q ^ (U * h) * N) g = R.eval ((q ^ (U * h) * N : ℕ) : K))
    (c d : ℕ) (hc : 0 < c) :
    ∀ h ≥ H, ∀ N : ℕ, 0 < N → N ≡ 1 [MOD T * d] →
      PowerSeries.coeff (q ^ (U * c * h) * N) g = R.eval ((q ^ (U * c * h) * N : ℕ) : K) := by
  intro h hh N hN hmod
  have hle : H ≤ c * h := hh.trans (Nat.le_mul_of_pos_left h hc)
  have := hR (c * h) hle N hN (hmod.of_mul_right d)
  rwa [← mul_assoc] at this

theorem along_zero (q : ℕ) : Along q 0 :=
  ⟨1, 1, 0, Nat.one_pos, Nat.one_pos, 0, fun _ _ _ _ _ => by simp⟩

theorem along_add {q : ℕ} {f g : Series} (hf : Along q f) (hg : Along q g) : Along q (f + g) := by
  obtain ⟨U₁, T₁, H₁, hU₁, hT₁, R₁, h₁⟩ := hf
  obtain ⟨U₂, T₂, H₂, hU₂, hT₂, R₂, h₂⟩ := hg
  refine ⟨U₁ * U₂, T₁ * T₂, max H₁ H₂, Nat.mul_pos hU₁ hU₂, Nat.mul_pos hT₁ hT₂, R₁ + R₂, ?_⟩
  intro h hh N hN hmod
  have a₁ := along_mono h₁ U₂ T₂ hU₂ h (le_of_max_le_left hh) N hN hmod
  have a₂ := along_mono h₂ U₁ T₁ hU₁ h (le_of_max_le_right hh) N hN
    (by rwa [mul_comm T₂ T₁])
  rw [mul_comm U₂ U₁] at a₂
  rw [map_add, a₁, a₂, Polynomial.eval_add]

theorem along_smul {q : ℕ} {g : Series} (c : K) (hg : Along q g) : Along q (c • g) := by
  obtain ⟨U, T, H, hU, hT, R, h⟩ := hg
  refine ⟨U, T, H, hU, hT, Polynomial.C c * R, fun h' hh N hN hmod => ?_⟩
  rw [PowerSeries.coeff_smul, h h' hh N hN hmod, Polynomial.eval_mul, Polynomial.eval_C,
    smul_eq_mul]

/-- A value of a Dirichlet character at an integer is `0` or a `φ(level)`-th root of
unity. -/
theorem char_value (ℓ : Label) (q : ℕ) :
    ℓ.χ (q : ZMod ℓ.level) = 0 ∨ ℓ.χ (q : ZMod ℓ.level) ^ Nat.totient ℓ.level = 1 := by
  by_cases hu : IsUnit (q : ZMod ℓ.level)
  · right
    have : NeZero ℓ.level := ⟨ℓ.positive.ne'⟩
    have e : (q : ZMod ℓ.level) = ((hu.unit : (ZMod ℓ.level)ˣ) : ZMod ℓ.level) := hu.unit_spec.symm
    rw [e, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]
  · left
    exact MulChar.map_nonunit _ hu

theorem pow_const (x : K) {U : ℕ} (hU : 0 < U) (hx : x = 0 ∨ x ^ U = 1) (i h : ℕ)
    (hh : i + 1 ≤ h) : x ^ (U * h - i) = x ^ (U * (i + 1) - i) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hh
  have hA : i + 1 ≤ U * (i + 1) := Nat.le_mul_of_pos_left _ hU
  have e : U * (i + 1 + t) - i = U * t + (U * (i + 1) - i) := by
    rw [mul_add]
    generalize U * (i + 1) = A at hA ⊢
    generalize U * t = B
    omega
  rcases hx with hx | hx
  · rw [hx, zero_pow (by omega), zero_pow (by omega)]
  · rw [e, pow_add, pow_mul, hx, one_pow, one_mul]

theorem coeff_V_seed (d n : ℕ) (c : ℕ →* K) :
    PowerSeries.coeff n (V d (seed c)) =
      if d ∣ n then (if n / d = 0 then 0 else c (n / d)) else 0 := by
  rw [coeff_V, seed, PowerSeries.coeff_mk]

/-- A dilated seed has the property `Along q`. -/
theorem along_gen {q : ℕ} (hq : q.Prime) {d : ℕ} (hd : 0 < d) (b : Option Label) :
    Along q (V d (seed (seedSequence b))) := by
  have q1 : 1 < q := hq.one_lt
  cases b with
  | none =>
    refine ⟨1, 1, d + 1, Nat.one_pos, Nat.one_pos, 0, fun h hh N hN _ => ?_⟩
    rw [Polynomial.eval_zero, coeff_V_seed, one_mul]
    have big : d < q ^ h * N := by
      have h1 : h < q ^ h := Nat.lt_pow_self (n := h) q1
      have h2 : q ^ h ≤ q ^ h * N := Nat.le_mul_of_pos_right _ hN
      calc d < h := by omega
        _ < q ^ h := h1
        _ ≤ q ^ h * N := h2
    split_ifs with h1 h2
    · rfl
    · have ne1 : q ^ h * N / d ≠ 1 := by
        intro e
        have hc := Nat.div_mul_cancel h1
        rw [e, one_mul] at hc
        rw [← hc] at big
        exact lt_irrefl d big
      show impulse (q ^ h * N / d) = 0
      simp [impulse, ne1]
    · rfl
  | some ℓ =>
    obtain ⟨i, d', hd', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' q q1.ne'
    have d'pos : 0 < d' := Nat.pos_of_ne_zero fun h => by simp [h] at hd
    by_cases h1 : d' = 1
    · subst h1
      have Upos : 0 < ℓ.level.totient := Nat.totient_pos.2 ℓ.positive
      have dpos : 0 < q ^ i * 1 := Nat.mul_pos (pow_pos hq.pos i) Nat.one_pos
      refine ⟨ℓ.level.totient, ℓ.level, i + 1, Upos, ℓ.positive,
        Polynomial.C (ℓ.χ (q : ZMod ℓ.level) ^ (ℓ.level.totient * (i + 1) - i) *
          (((q ^ i * 1 : ℕ) : K) ^ ℓ.weight)⁻¹) * Polynomial.X ^ ℓ.weight, ?_⟩
      intro h hh N hN hmod
      have hi : i ≤ ℓ.level.totient * h :=
        le_trans (by omega) (Nat.le_mul_of_pos_left h Upos)
      have split : q ^ (ℓ.level.totient * h) * N =
          q ^ i * 1 * (q ^ (ℓ.level.totient * h - i) * N) := by
        rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      have dvd : q ^ i * 1 ∣ q ^ (ℓ.level.totient * h) * N := ⟨_, split⟩
      have quot : q ^ (ℓ.level.totient * h) * N / (q ^ i * 1) =
          q ^ (ℓ.level.totient * h - i) * N := by
        rw [split, Nat.mul_div_cancel_left _ dpos]
      have qpos : q ^ (ℓ.level.totient * h - i) * N ≠ 0 :=
        (Nat.mul_pos (pow_pos hq.pos _) hN).ne'
      rw [coeff_V_seed, quot]
      simp only [dvd, qpos, ↓reduceIte]
      change ℓ.sequence (q ^ (ℓ.level.totient * h - i) * N) = _
      rw [labelValue]
      have hN1 : ((N : ℕ) : ZMod ℓ.level) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff N 1 ℓ.level).2 hmod
        rwa [Nat.cast_one] at this
      have hχ : ℓ.χ (((q ^ (ℓ.level.totient * h - i) * N : ℕ)) : ZMod ℓ.level) =
          ℓ.χ (q : ZMod ℓ.level) ^ (ℓ.level.totient * (i + 1) - i) := by
        rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hN1, map_one, mul_one]
        exact pow_const _ Upos (char_value ℓ q) i h hh
      rw [hχ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        split, Nat.cast_mul (q ^ i * 1), mul_pow]
      have dK : ((q ^ i * 1 : ℕ) : K) ^ ℓ.weight ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast dpos.ne')
      field_simp
    · refine ⟨1, d', 0, Nat.one_pos, d'pos, 0, fun h _ N hN hmod => ?_⟩
      rw [Polynomial.eval_zero, coeff_V_seed]
      by_cases hdvd : q ^ i * d' ∣ q ^ (1 * h) * N
      · exfalso
        have hdN : d' ∣ q ^ (1 * h) * N := (Dvd.intro_left _ rfl).trans hdvd
        have hcop : Nat.Coprime d' (q ^ (1 * h)) :=
          (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hd')).symm
        have h2 : d' ∣ N := hcop.dvd_of_dvd_mul_left hdN
        have h3 : d' ∣ 1 :=
          Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 h2))
        exact h1 (Nat.dvd_one.1 h3)
      · simp only [hdvd, ↓reduceIte]

/-- Every finite sum of dilated seeds has the property `Along q`. -/
theorem along_seedSpace {q : ℕ} (hq : q.Prime) {g : Series} (hg : g ∈ seedSpace) :
    Along q g := by
  induction hg using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d, hd, b, rfl⟩ := h
    exact along_gen hq hd b
  | zero => exact along_zero q
  | add x y _ _ hx hy => exact along_add hx hy
  | smul c x _ hx => exact along_smul c hx

/-! ### Polynomials of distinct degrees -/

/-- `C(U Y + a, a)` as a polynomial in `Y`. -/
def binomPoly (U a : ℕ) : Polynomial K :=
  Polynomial.C ((a.factorial : K)⁻¹) *
    (ascPochhammer K a).comp (Polynomial.C (U : K) * Polynomial.X + Polynomial.C 1)

theorem binomPoly_eval (U a h : ℕ) :
    (binomPoly U a).eval (h : K) = ((U * h + a).choose a : K) := by
  have e : (U : K) * h + 1 = ((U * h + 1 : ℕ) : K) := by push_cast; ring
  simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X]
  rw [e, ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))]

theorem binomPoly_natDegree {U : ℕ} (hU : 0 < U) (a : ℕ) : (binomPoly U a).natDegree = a := by
  have hU' : (U : K) ≠ 0 := Nat.cast_ne_zero.mpr hU.ne'
  have hfa : ((a.factorial : K))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))
  rw [binomPoly, Polynomial.natDegree_C_mul hfa, Polynomial.natDegree_comp,
    ascPochhammer_natDegree, Polynomial.natDegree_linear hU', mul_one]

theorem binomPoly_ne_zero (U a : ℕ) : binomPoly U a ≠ 0 := by
  intro h
  have := binomPoly_eval U a 0
  rw [h, Polynomial.eval_zero] at this
  simp at this

/-- Polynomials of distinct positive degrees and the constants are linearly independent. -/
theorem coeff_zero_of_degrees {ι : Type} (J : Finset ι) (B : ι → Polynomial K) (d : ι → ℕ)
    (hd : Set.InjOn d J) (hdeg : ∀ i ∈ J, (B i).natDegree = d i)
    (hlc : ∀ i ∈ J, (B i).leadingCoeff ≠ 0) (hpos : ∀ i ∈ J, 0 < d i) (x : ι → K) (y : K)
    (h : ∑ i ∈ J, Polynomial.C (x i) * B i = Polynomial.C y) : ∀ i ∈ J, x i = 0 := by
  by_contra hne
  have hex : ∃ i ∈ J, x i ≠ 0 := by
    by_contra h'
    exact hne fun i hi => by_contra fun hx => h' ⟨i, hi, hx⟩
  have ne : (J.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i, hi, hx⟩ := hex
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hx⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ d ne
  obtain ⟨hjJ, hxj⟩ := Finset.mem_filter.1 hj
  have hc := congrArg (fun P => Polynomial.coeff P (d j)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hc
  rw [Polynomial.coeff_C, ite_eq_right (hpos j hjJ).ne'] at hc
  rw [Finset.sum_eq_single j] at hc
  · rw [← hdeg j hjJ, Polynomial.coeff_natDegree] at hc
    exact mul_ne_zero hxj (hlc j hjJ) hc
  · intro i hi hij
    by_cases hxi : x i = 0
    · rw [hxi, zero_mul]
    · have hle := hmax i (Finset.mem_filter.2 ⟨hi, hxi⟩)
      have hlt : d i < d j := lt_of_le_of_ne hle fun e => hij (hd hi hjJ e)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg i hi]; exact hlt), mul_zero]
  · intro hj'
    exact absurd hjJ hj'

/-! ### Lemma `rotdiff`(2), one root of unity -/

/-- **Lemma `rotdiff`(2) for one root `η`.** For distinct pairs `(a_i, k_i)` with
`a_i ≥ 1`, coefficients `c_i` not all zero and a root of unity `η ≠ 1` with
`η^{p^e} = 1`, the combination `Σ_i c_i D_{a_i,k_i,η}` of the rotated differences is not
rational. Any alphabet of primes `S`, `p ≠ q` in `S`, and any `F_i` with `F_i(0) = 0`,
`(1 - Σ_{s ∈ S} V_s)^{a_i} F_i = z/(1-z)`. -/
theorem rotdiff_two (hs : PrimeSet S) (p q : S) (hpq : p ≠ q) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = geom)
    (c : ι → K) (hc : ∃ i, c i ≠ 0) (e : ℕ) {η : K} (hη : η ^ (p.val ^ e) = 1)
    (hη1 : η ≠ 1) :
    PowerSeries.rescale η (Moved.comb c k F) - Moved.comb c k F ∉ rational := by
  intro hr
  have pq : q.val.Prime := hs _ q.property
  have pp : p.val.Prime := hs _ p.property
  -- the combination lies in the family, hence it is a finite sum of dilated seeds
  have hA : ∀ i, AllowedRHS
      (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i)) := by
    intro i
    rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i) = geom
      from hF i]
    exact RotDiff.allowed_geom
  have memD : ∀ i, PowerSeries.rescale η (euler (k i) (F i)) - euler (k i) (F i) ∈ family hs :=
    fun i => (familyIff hs _).2
      (RotDiff.rotdiff_solution hs p (fun _ => 1) (a i) (k i) e hη (hz i) (hA i))
  have memF : PowerSeries.rescale η (Moved.comb c k F) - Moved.comb c k F ∈ family hs := by
    rw [Moved.rescale_comb]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (memD i)
  have hseed := rationalInFamily ((familyIff hs _).1 memF) hr
  obtain ⟨U, T, H, hU, hT, R, hR⟩ := along_seedSpace pq hseed
  -- parameters of the evaluation
  have upos : 0 < (p.val ^ e).totient := Nat.totient_pos.2 (pow_pos pp.pos e)
  have Mpos : 0 < ∏ s : S, s.val := Finset.prod_pos fun s _ => (hs _ s.property).pos
  have hR' := along_mono hR (p.val ^ e).totient ((∏ s : S, s.val) * p.val ^ e) upos
  set u := (p.val ^ e).totient with hu
  set M := ∏ s : S, s.val with hM
  set T' := T * (M * p.val ^ e) with hT'
  have T'pos : 0 < T' := Nat.mul_pos hT (Nat.mul_pos Mpos (pow_pos pp.pos e))
  have hcop : Nat.Coprime q.val (p.val ^ e) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes pq pp).2 fun h => hpq (Subtype.ext h).symm)
  have qmod : ∀ h, q.val ^ (U * u * h) ≡ 1 [MOD p.val ^ e] := by
    intro h
    have := (Nat.ModEq.pow_totient hcop).pow (U * h)
    rw [one_pow, ← pow_mul] at this
    rwa [show U * u * h = u * (U * h) by ring]
  -- properties of `N ≡ 1 (mod T')`
  have hNS : ∀ N, N ≡ 1 [MOD T'] → ∀ s : S, ¬ s.val ∣ N := by
    intro N hmod s hsN
    have h1 : N ≡ 1 [MOD M] := (hmod.of_mul_left T).of_mul_right _
    have h2 : N ≡ 1 [MOD s.val] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ (mem_univ s)) h1
    have h3 : s.val ∣ 1 :=
      Nat.modEq_zero_iff_dvd.1 (h2.symm.trans (Nat.modEq_zero_iff_dvd.2 hsN))
    exact (hs _ s.property).one_lt.ne' (Nat.dvd_one.1 h3)
  -- the coefficient identity along `n = q^{U u h} N`
  have hcoeff : ∀ h ≥ H, ∀ N, 0 < N → N ≡ 1 [MOD T'] →
      R.eval ((q.val ^ (U * u * h) * N : ℕ) : K) =
        (η - 1) * ∑ i, c i * (((q.val ^ (U * u * h) * N : ℕ) : K) ^ k i *
          ((a i + U * u * h).choose (U * u * h) : K)) := by
    intro h hh N hN hmod
    rw [← hR' h hh N hN hmod, coeff_D]
    have hηn : η ^ (q.val ^ (U * u * h) * N) = η := by
      have hm : q.val ^ (U * u * h) * N ≡ 1 * 1 [MOD p.val ^ e] :=
        (qmod h).mul ((hmod.of_mul_left T).of_mul_left M)
      rw [RotDiff.pow_modEq hη hm, mul_one, pow_one]
    rw [hηn]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_F hs q (a i) (hz i) (hF i) hN (hNS N hmod) (U * u * h)]
  -- for each `h ≥ H`, `R` is the polynomial `Σ_i (η - 1) c_i C(a_i + U u h, U u h) X^{k_i}`
  have hpoly : ∀ h ≥ H, R = ∑ i, Polynomial.C ((η - 1) * c i *
      ((a i + U * u * h).choose (U * u * h) : K)) * Polynomial.X ^ k i := by
    intro h hh
    apply Polynomial.eq_of_infinite_eval_eq
    let f : ℕ → K := fun t => ((q.val ^ (U * u * h) * (1 + T' * t) : ℕ) : K)
    have finj : Function.Injective f := by
      intro t₁ t₂ ht
      have h1 := Nat.cast_injective ht
      have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos pq.pos _) h1
      have h3 : T' * t₁ = T' * t₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left T'pos h3
    refine Set.infinite_of_injective_forall_mem finj fun t => ?_
    have hmod : 1 + T' * t ≡ 1 [MOD T'] := by
      show (1 + T' * t) % T' = 1 % T'
      exact Nat.add_mul_mod_self_left 1 T' t
    show R.eval (f t) = _
    rw [hcoeff h hh _ (by omega) hmod, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  -- extract one exponent `k₀`
  obtain ⟨i₀, hi₀⟩ := hc
  set J := Finset.univ.filter fun i => k i₀ = k i with hJ
  have hi₀J : i₀ ∈ J := Finset.mem_filter.2 ⟨mem_univ _, rfl⟩
  have hconst : ∀ h ≥ H, ∑ i ∈ J, (η - 1) * c i * ((U * u * h + a i).choose (a i) : K) =
      R.coeff (k i₀) := by
    intro h hh
    rw [hpoly h hh, Polynomial.finsetSum_coeff, hJ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1
    · have hsym : (a i + U * u * h).choose (U * u * h) = (U * u * h + a i).choose (a i) := by
        rw [add_comm, Nat.choose_symm_add]
      rw [hsym]
    · rfl
  -- a polynomial in `h` with infinitely many roots
  have hzero : ∑ i ∈ J, Polynomial.C ((η - 1) * c i) * binomPoly (U * u) (a i) -
      Polynomial.C (R.coeff (k i₀)) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have ginj : Function.Injective fun t : ℕ => ((H + t : ℕ) : K) :=
      fun t₁ t₂ ht => by have := Nat.cast_injective ht; omega
    refine Set.infinite_of_injective_forall_mem ginj fun t => ?_
    show Polynomial.IsRoot _ _
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_C,
      ← hconst (H + t) (by omega), sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval]
  have hinjJ : Set.InjOn a J := by
    intro i hi j hj hij
    have hki := (Finset.mem_filter.1 hi).2
    have hkj := (Finset.mem_filter.1 hj).2
    exact hinj (Prod.ext hij (hki.symm.trans hkj))
  have := coeff_zero_of_degrees J (fun i => binomPoly (U * u) (a i)) a hinjJ
    (fun i _ => binomPoly_natDegree (Nat.mul_pos hU upos) (a i))
    (fun i _ => Polynomial.leadingCoeff_ne_zero.2 (binomPoly_ne_zero _ _))
    (fun i _ => ha i) (fun i => (η - 1) * c i) (R.coeff (k i₀)) (sub_eq_zero.1 hzero) i₀ hi₀J
  exact mul_ne_zero (sub_ne_zero.2 hη1) hi₀ this

/-- The first paragraph of the proof of Corollary `movedpoints`, now unconditional:
`CandidateI.Moved.moved` with its hypothesis `hg` supplied by `rotdiff_two`. For a
three-prime alphabet `S = {p, q, r}` and the series `F_{a_i}`, the value of
`f(ηz) - f(z)`, `f = Σ c_i θ^{k_i} F_{a_i}`, at every contracting place is transcendental. -/
theorem moved_step {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = geom)
    (c : ι → K) (hc : ∃ i, c i ≠ 0) (e : ℕ) {η : K} (hη : η ^ (p.val ^ e) = 1)
    (hη1 : η ≠ 1) (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K}
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    Transcendental K
      (values51 φ α (fun _ : Unit => PowerSeries.rescale η (Moved.comb c k F) -
        Moved.comb c k F) ()) := by
  have hA : ∀ i, AllowedRHS
      (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i)) := by
    intro i
    rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i) = geom
      from hF i]
    exact RotDiff.allowed_geom
  exact Moved.moved hs p q r hS (fun _ => 1) a k c e hη F hz hA
    (rotdiff_two hs p q hpq a k ha hinj F hz hF c hc e hη hη1) v φ nz lt

end

end CandidateI.RotDiffTwo
