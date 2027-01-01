import CandidateI.RotDiffTwo

/-!
# Lemma 16.7(2) of Article I (Rotated differences), several roots of unity

Printed statement (label `rotdiff`, part (2)): for finitely many distinct pairs `(a, k)` and finitely many
distinct roots of unity `η ≠ 1` of `p`-power order, the series
`D_{a,k,η}(z) = (θ^k F_a)(ηz) - (θ^k F_a)(z)` are linearly independent modulo `K(z)`.

`CandidateI.RotDiffTwo.rotdiff_two` is the case of one root. With several roots the coefficients at indices
divisible by `p` are needed.

* `coeff_F`: for `N` prime to every prime of `S`, the coefficient of `F_a` at `p^s q^m N` is
  `weight a s m = ∑_{i ≤ s} C(a+i-1, i) C(a+i+m, m)`, the value `W_a(s, m)` of the article.
* `weightPoly`: for `a ≥ 1` this is a polynomial in `m` of degree `a + s`.
* `alongAt_seedSpace`: along `n = q^{Uh} M`, `M ≡ r (mod T)`, the coefficients of a finite sum of dilated
  seeds are the values of one polynomial at `n`.
* `separate`: the characters `n ↦ η^n` are independent, together with the trivial one.
* `rotdiff_two`: the printed statement, for any alphabet `S` with two primes `p ≠ q`, as linear independence
  of the classes for a finite family with distinct triples `(a_i, k_i, η_i)`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto
open scoped Classical

namespace CandidateI.Orbits.RotDiff
noncomputable section

/-! ### The numbers `W_a(s, m)` -/

/-- `W_a(s, m) = ∑_{i ≤ s} C(a+i-1, i) C(a+i+m, m)`. -/
def weight (t s m : ℕ) : ℕ := ∑ i ∈ range (s + 1), (t + i - 1).choose i * (t + i + m).choose m

theorem weight_first (t m : ℕ) : weight t 0 m = (t + m).choose m := by simp [weight]

theorem weight_succ (t s m : ℕ) :
    weight t (s + 1) m = weight t s m + (t + s).choose (s + 1) * (t + s + 1 + m).choose m := by
  rw [weight, sum_range_succ]
  rfl

theorem weight_none (s m : ℕ) : weight 0 s m = 1 := by
  induction s with
  | zero => simp [weight_first]
  | succ s ih => rw [weight_succ, ih, zero_add, Nat.choose_succ_self, zero_mul, add_zero]

theorem weight_last (t s : ℕ) : weight t s 0 = (t + s).choose s := by
  induction s with
  | zero => simp [weight_first]
  | succ s ih =>
    rw [weight_succ, ih, Nat.choose_zero_right, mul_one, ← add_assoc, Nat.choose_succ_succ']

theorem weight_pascal (t s m : ℕ) : weight t s (m + 1) + weight (t + 1) s m =
    (t + s).choose s * (t + s + m + 2).choose (m + 1) := by
  induction s with
  | zero =>
    rw [weight_first, weight_first, Nat.choose_zero_right, one_mul, add_zero,
      show t + m + 2 = (t + (m + 1)) + 1 by ring, Nat.choose_succ_succ',
      show t + 1 + m = t + (m + 1) by ring]
    exact add_comm _ _
  | succ s ih =>
    have e1 : (t + (s + 1)).choose (s + 1) = (t + s).choose s + (t + s).choose (s + 1) := by
      rw [← add_assoc, Nat.choose_succ_succ']
    have e2 : (t + (s + 1) + m + 2).choose (m + 1) =
        (t + s + m + 2).choose m + (t + s + m + 2).choose (m + 1) := by
      rw [show t + (s + 1) + m + 2 = (t + s + m + 2) + 1 by ring, Nat.choose_succ_succ']
    have e3 : (t + 1 + s).choose (s + 1) = (t + s).choose s + (t + s).choose (s + 1) := by
      rw [← e1]
      congr 1
      ring
    rw [weight_succ, weight_succ, e1, e2, e3, show t + s + 1 + (m + 1) = t + s + m + 2 by ring,
      show t + 1 + s + 1 + m = t + s + m + 2 by ring]
    have := ih
    calc weight t s (m + 1) + (t + s).choose (s + 1) * (t + s + m + 2).choose (m + 1) +
          (weight (t + 1) s m + ((t + s).choose s + (t + s).choose (s + 1)) *
            (t + s + m + 2).choose m)
        = (weight t s (m + 1) + weight (t + 1) s m) +
            (t + s).choose (s + 1) * (t + s + m + 2).choose (m + 1) +
            ((t + s).choose s + (t + s).choose (s + 1)) * (t + s + m + 2).choose m := by ring
      _ = _ := by rw [this]; ring

/-! ### Coefficients of `F_a` at `p^s q^m N` -/

variable {S : Alphabet}

theorem dvd_iff (hs : PrimeSet S) (p q r : S) {s m N : ℕ} (hN : ∀ s : S, ¬ s.val ∣ N) :
    r.val ∣ p.val ^ s * (q.val ^ m * N) ↔ (r = p ∧ 0 < s) ∨ (r = q ∧ 0 < m) := by
  have h := RotDiffTwo.dvd_iff_of_coprime hs p r (m := s) (N := 1)
    fun x hx => (hs _ x.property).one_lt.ne' (Nat.dvd_one.mp hx)
  rw [mul_one] at h
  rw [(hs _ r.property).dvd_mul, h, RotDiffTwo.dvd_iff_of_coprime hs q r hN]

theorem coeff_P (hs : PrimeSet S) (p q : S) (hpq : p ≠ q) {N : ℕ} (hN : ∀ s : S, ¬ s.val ∣ N)
    (G : Series) (s m : ℕ) :
    PowerSeries.coeff (p.val ^ s * (q.val ^ m * N)) (applyOp S (1 - ∑ s : S, C (1 : K) * X s) G) =
      PowerSeries.coeff (p.val ^ s * (q.val ^ m * N)) G -
        ((if 0 < s then PowerSeries.coeff (p.val ^ (s - 1) * (q.val ^ m * N)) G else 0) +
          (if 0 < m then PowerSeries.coeff (p.val ^ s * (q.val ^ (m - 1) * N)) G else 0)) := by
  rw [RotDiffTwo.coeff_P, Fintype.sum_eq_add p q hpq]
  · congr 2
    · by_cases h : 0 < s
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have dvd := (dvd_iff hs p q p hN (s := s + 1) (m := m)).mpr (Or.inl ⟨rfl, h⟩)
        have quot : p.val ^ (s + 1) * (q.val ^ m * N) / p.val = p.val ^ s * (q.val ^ m * N) := by
          rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (hs _ p.property).pos]
        simp only [Nat.succ_eq_add_one] at dvd ⊢
        rw [ite_eq_left dvd, quot, ite_eq_left (Nat.succ_pos s), Nat.add_sub_cancel]
      · have ndvd : ¬ p.val ∣ p.val ^ s * (q.val ^ m * N) := fun d =>
          ((dvd_iff hs p q p hN).mp d).elim (fun x => h x.2) fun x => hpq x.1
        rw [ite_eq_right ndvd, ite_eq_right h]
    · by_cases h : 0 < m
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have dvd := (dvd_iff hs p q q hN (s := s) (m := m + 1)).mpr (Or.inr ⟨rfl, h⟩)
        have quot : p.val ^ s * (q.val ^ (m + 1) * N) / q.val = p.val ^ s * (q.val ^ m * N) := by
          rw [show p.val ^ s * (q.val ^ (m + 1) * N) = q.val * (p.val ^ s * (q.val ^ m * N)) by ring,
            Nat.mul_div_cancel_left _ (hs _ q.property).pos]
        simp only [Nat.succ_eq_add_one] at dvd ⊢
        rw [ite_eq_left dvd, quot, ite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel]
      · have ndvd : ¬ q.val ∣ p.val ^ s * (q.val ^ m * N) := fun d =>
          ((dvd_iff hs p q q hN).mp d).elim (fun x => hpq x.1.symm) fun x => h x.2
        rw [ite_eq_right ndvd, ite_eq_right h]
  · intro r hr
    exact ite_eq_right fun d => ((dvd_iff hs p q r hN).mp d).elim (fun x => hr.1 x.1) fun x => hr.2 x.1

/-- `[z^{p^s q^m N}] F_a = W_a(s, m)` when `N > 0` is prime to every prime of `S`. -/
theorem coeff_F (hs : PrimeSet S) (p q : S) (hpq : p ≠ q) (a : ℕ) {F : Series}
    (hz : PowerSeries.constantCoeff F = 0)
    (hF : applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a) F = RotDiffTwo.geom) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ s : S, ¬ s.val ∣ N) (s m : ℕ) :
    PowerSeries.coeff (p.val ^ s * (q.val ^ m * N)) F = (weight a s m : K) := by
  set P := (1 - ∑ s : S, C (1 : K) * X s) with hP
  have step (j : ℕ) : applyOp S (P ^ (j + 1)) F = applyOp S P (applyOp S (P ^ j) F) := by
    rw [pow_succ', opMul hs _ _ hz]
  have main : ∀ t, t ≤ a → ∀ s m,
      PowerSeries.coeff (p.val ^ s * (q.val ^ m * N)) (applyOp S (P ^ (a - t)) F) =
        (weight t s m : K) := by
    intro t
    induction t with
    | zero =>
      intro _ s m
      have hne : p.val ^ s * (q.val ^ m * N) ≠ 0 :=
        (Nat.mul_pos (pow_pos (hs _ p.property).pos s)
          (Nat.mul_pos (pow_pos (hs _ q.property).pos m) hN0)).ne'
      rw [Nat.sub_zero, hF, RotDiffTwo.geom, PowerSeries.coeff_mk, ite_eq_right hne, weight_none,
        Nat.cast_one]
    | succ t ih =>
      intro ht
      set G := applyOp S (P ^ (a - (t + 1))) F with hG
      have e : a - t = (a - (t + 1)) + 1 := by omega
      have hG1 (s m : ℕ) : PowerSeries.coeff (p.val ^ s * (q.val ^ m * N)) G = (weight t s m : K) +
          ((if 0 < s then PowerSeries.coeff (p.val ^ (s - 1) * (q.val ^ m * N)) G else 0) +
            (if 0 < m then PowerSeries.coeff (p.val ^ s * (q.val ^ (m - 1) * N)) G else 0)) := by
        have h := ih (by omega) s m
        rw [e, step, ← hG, hP, coeff_P hs p q hpq hN] at h
        exact sub_eq_iff_eq_add.mp h
      intro s
      induction s with
      | zero =>
        intro m
        induction m with
        | zero => rw [hG1 0 0]; simp [weight_first]
        | succ m ihm =>
          have pas := weight_pascal t 0 m
          rw [Nat.choose_zero_right, one_mul, add_zero] at pas
          have new : weight (t + 1) 0 (m + 1) = weight t 0 (m + 1) + weight (t + 1) 0 m := by
            rw [pas, weight_first]
            congr 1
            ring
          rw [hG1 0 (m + 1), ite_eq_right (lt_irrefl 0), ite_eq_left (Nat.succ_pos m),
            Nat.add_sub_cancel, ihm, new, zero_add, Nat.cast_add]
      | succ s ihs =>
        intro m
        induction m with
        | zero =>
          have new : weight (t + 1) (s + 1) 0 = weight t (s + 1) 0 + weight (t + 1) s 0 := by
            rw [weight_succ, weight_last t (s + 1), Nat.choose_zero_right, mul_one, add_comm]
            congr 2
            ring
          rw [hG1 (s + 1) 0, ite_eq_left (Nat.succ_pos s), ite_eq_right (lt_irrefl 0), add_zero,
            Nat.add_sub_cancel, ihs 0, new, Nat.cast_add]
        | succ m ihm =>
          have new : weight (t + 1) (s + 1) (m + 1) =
              weight t (s + 1) (m + 1) + (weight (t + 1) s (m + 1) + weight (t + 1) (s + 1) m) := by
            have pas := weight_pascal t (s + 1) m
            have e1 : (t + 1 + s).choose (s + 1) = (t + (s + 1)).choose (s + 1) := by
              congr 1
              ring
            have e2 : (t + 1 + s + 1 + (m + 1)).choose (m + 1) = (t + (s + 1) + m + 2).choose (m + 1) := by
              congr 1
              ring
            rw [weight_succ (t + 1) s (m + 1), e1, e2, ← pas]
            ring
          rw [hG1 (s + 1) (m + 1), ite_eq_left (Nat.succ_pos s), ite_eq_left (Nat.succ_pos m),
            Nat.add_sub_cancel, Nat.add_sub_cancel, ihs (m + 1), ihm, new, Nat.cast_add, Nat.cast_add]
  have := main a le_rfl s m
  rwa [Nat.sub_self, pow_zero, opOne] at this

/-- `W_a(s, U Y)` as a polynomial in `Y`. -/
def weightPoly (U a s : ℕ) : Polynomial K :=
  ∑ i ∈ range (s + 1), Polynomial.C ((a + i - 1).choose i : K) * RotDiffTwo.binomPoly U (a + i)

theorem weightPoly_eval (U a s h : ℕ) :
    (weightPoly U a s).eval (h : K) = (weight a s (U * h) : K) := by
  rw [weightPoly, Polynomial.eval_finsetSum, weight, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, RotDiffTwo.binomPoly_eval, Nat.cast_mul,
    ← Nat.choose_symm_add, add_comm (U * h)]

theorem weightPoly_natDegree {U : ℕ} (hU : 0 < U) {a : ℕ} (ha : 0 < a) (s : ℕ) :
    (weightPoly U a s).natDegree = a + s := by
  have last : (Polynomial.C ((a + s - 1).choose s : K) * RotDiffTwo.binomPoly U (a + s)).natDegree =
      a + s := by
    rw [Polynomial.natDegree_C_mul, RotDiffTwo.binomPoly_natDegree hU]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [weightPoly, sum_range_succ, Polynomial.natDegree_add_eq_right_of_natDegree_lt, last]
  rw [last]
  cases s with
  | zero =>
    simp only [range_zero, sum_empty, Polynomial.natDegree_zero]
    omega
  | succ s =>
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := a + s) _ _ fun i hi => ?_)
      (by omega)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [RotDiffTwo.binomPoly_natDegree hU]
    have := mem_range.mp hi
    omega

/-! ### Finite sums of dilated seeds along `q^{Uh} M`, `M ≡ r` -/

/-- Along `n = q^{Uh} M` (`h ≥ H`, `M > 0`, `M ≡ r mod T`) the coefficients of `g` are the values of one
polynomial at `n`. -/
def AlongAt (q r : ℕ) (g : Series) : Prop :=
  ∃ U T H : ℕ, 0 < U ∧ 0 < T ∧ ∃ R : Polynomial K, ∀ h ≥ H, ∀ M : ℕ, 0 < M →
    M ≡ r [MOD T] →
      PowerSeries.coeff (q ^ (U * h) * M) g = R.eval ((q ^ (U * h) * M : ℕ) : K)

theorem alongAt_mono {q r : ℕ} {g : Series} {U T H : ℕ} {R : Polynomial K}
    (hR : ∀ h ≥ H, ∀ M : ℕ, 0 < M → M ≡ r [MOD T] →
      PowerSeries.coeff (q ^ (U * h) * M) g = R.eval ((q ^ (U * h) * M : ℕ) : K))
    (c d : ℕ) (hc : 0 < c) :
    ∀ h ≥ H, ∀ M : ℕ, 0 < M → M ≡ r [MOD T * d] →
      PowerSeries.coeff (q ^ (U * c * h) * M) g = R.eval ((q ^ (U * c * h) * M : ℕ) : K) := by
  intro h hh M hM hmod
  have hle : H ≤ c * h := hh.trans (Nat.le_mul_of_pos_left h hc)
  have := hR (c * h) hle M hM (hmod.of_mul_right d)
  rwa [← mul_assoc] at this

theorem alongAt_add {q r : ℕ} {f g : Series} (hf : AlongAt q r f) (hg : AlongAt q r g) :
    AlongAt q r (f + g) := by
  obtain ⟨U₁, T₁, H₁, hU₁, hT₁, R₁, h₁⟩ := hf
  obtain ⟨U₂, T₂, H₂, hU₂, hT₂, R₂, h₂⟩ := hg
  refine ⟨U₁ * U₂, T₁ * T₂, max H₁ H₂, Nat.mul_pos hU₁ hU₂, Nat.mul_pos hT₁ hT₂, R₁ + R₂, ?_⟩
  intro h hh M hM hmod
  have a₁ := alongAt_mono h₁ U₂ T₂ hU₂ h (le_of_max_le_left hh) M hM hmod
  have a₂ := alongAt_mono h₂ U₁ T₁ hU₁ h (le_of_max_le_right hh) M hM
    (by rwa [mul_comm T₂ T₁])
  rw [mul_comm U₂ U₁] at a₂
  rw [map_add, a₁, a₂, Polynomial.eval_add]

theorem alongAt_smul {q r : ℕ} {g : Series} (c : K) (hg : AlongAt q r g) : AlongAt q r (c • g) := by
  obtain ⟨U, T, H, hU, hT, R, h⟩ := hg
  refine ⟨U, T, H, hU, hT, Polynomial.C c * R, fun h' hh M hM hmod => ?_⟩
  rw [PowerSeries.coeff_smul, h h' hh M hM hmod, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]

/-- A dilated seed has the property `AlongAt q r`. -/
theorem alongAt_gen {q : ℕ} (hq : q.Prime) (r : ℕ) {d : ℕ} (hd : 0 < d) (b : Option Label) :
    AlongAt q r (V d (seed (seedSequence b))) := by
  have q1 : 1 < q := hq.one_lt
  cases b with
  | none =>
    refine ⟨1, 1, d + 1, Nat.one_pos, Nat.one_pos, 0, fun h hh M hM _ => ?_⟩
    rw [Polynomial.eval_zero, RotDiffTwo.coeff_V_seed, one_mul]
    have big : d < q ^ h * M := by
      calc d < h := by omega
        _ < q ^ h := Nat.lt_pow_self (n := h) q1
        _ ≤ q ^ h * M := Nat.le_mul_of_pos_right _ hM
    split_ifs with h1 h2
    · rfl
    · have ne1 : q ^ h * M / d ≠ 1 := by
        intro e
        have hc := Nat.div_mul_cancel h1
        rw [e, one_mul] at hc
        rw [← hc] at big
        exact lt_irrefl d big
      show impulse (q ^ h * M / d) = 0
      simp [impulse, ne1]
    · rfl
  | some ℓ =>
    obtain ⟨i, d', hd', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' q q1.ne'
    have d'pos : 0 < d' := Nat.pos_of_ne_zero fun h => by simp [h] at hd
    have Upos : 0 < ℓ.level.totient := Nat.totient_pos.2 ℓ.positive
    have Tpos : 0 < d' * ℓ.level := Nat.mul_pos d'pos ℓ.positive
    have cop : Nat.Coprime d' q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hd').symm
    by_cases h1 : d' ∣ r
    · obtain ⟨r', rfl⟩ := h1
      have dpos : 0 < q ^ i * d' := hd
      refine ⟨ℓ.level.totient, d' * ℓ.level, i + 1, Upos, Tpos,
        Polynomial.C (ℓ.χ (q : ZMod ℓ.level) ^ (ℓ.level.totient * (i + 1) - i) *
          ℓ.χ (r' : ZMod ℓ.level) * (((q ^ i * d' : ℕ) : K) ^ ℓ.weight)⁻¹) *
            Polynomial.X ^ ℓ.weight, ?_⟩
      intro h hh M hM hmod
      have hdM : d' ∣ M := by
        have hm := hmod.of_mul_right ℓ.level
        exact Nat.modEq_zero_iff_dvd.1 (hm.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)))
      obtain ⟨M', rfl⟩ := hdM
      have hmod' : M' ≡ r' [MOD ℓ.level] := Nat.ModEq.mul_left_cancel' d'pos.ne' hmod
      have hM' : 0 < M' := Nat.pos_of_ne_zero fun h => by simp [h] at hM
      have hi : i ≤ ℓ.level.totient * h :=
        le_trans (by omega) (Nat.le_mul_of_pos_left h Upos)
      have split : q ^ (ℓ.level.totient * h) * (d' * M') =
          q ^ i * d' * (q ^ (ℓ.level.totient * h - i) * M') := by
        calc q ^ (ℓ.level.totient * h) * (d' * M')
            = q ^ (i + (ℓ.level.totient * h - i)) * (d' * M') := by rw [Nat.add_sub_cancel' hi]
          _ = _ := by rw [pow_add]; ring
      have dvd : q ^ i * d' ∣ q ^ (ℓ.level.totient * h) * (d' * M') := ⟨_, split⟩
      have quot : q ^ (ℓ.level.totient * h) * (d' * M') / (q ^ i * d') =
          q ^ (ℓ.level.totient * h - i) * M' := by
        rw [split, Nat.mul_div_cancel_left _ dpos]
      have qpos : q ^ (ℓ.level.totient * h - i) * M' ≠ 0 :=
        (Nat.mul_pos (pow_pos hq.pos _) hM').ne'
      rw [RotDiffTwo.coeff_V_seed, quot]
      simp only [dvd, qpos, ↓reduceIte]
      change ℓ.sequence (q ^ (ℓ.level.totient * h - i) * M') = _
      rw [labelValue]
      have hN1 : ((M' : ℕ) : ZMod ℓ.level) = (r' : ZMod ℓ.level) :=
        (ZMod.natCast_eq_natCast_iff M' r' ℓ.level).2 hmod'
      have hχ : ℓ.χ (((q ^ (ℓ.level.totient * h - i) * M' : ℕ)) : ZMod ℓ.level) =
          ℓ.χ (q : ZMod ℓ.level) ^ (ℓ.level.totient * (i + 1) - i) * ℓ.χ (r' : ZMod ℓ.level) := by
        rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hN1,
          RotDiffTwo.pow_const _ Upos (RotDiffTwo.char_value ℓ q) i h hh]
      rw [hχ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        split, Nat.cast_mul (q ^ i * d'), mul_pow]
      have dK : ((q ^ i * d' : ℕ) : K) ^ ℓ.weight ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast dpos.ne')
      field_simp
    · refine ⟨1, d', 0, Nat.one_pos, d'pos, 0, fun h _ M hM hmod => ?_⟩
      rw [Polynomial.eval_zero, RotDiffTwo.coeff_V_seed]
      by_cases hdvd : q ^ i * d' ∣ q ^ (1 * h) * M
      · exfalso
        have hdM : d' ∣ q ^ (1 * h) * M := (Dvd.intro_left _ rfl).trans hdvd
        have h2 : d' ∣ M := (cop.pow_right (1 * h)).dvd_of_dvd_mul_left hdM
        exact h1 (Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 h2)))
      · simp only [hdvd, ↓reduceIte]

/-- Every finite sum of dilated seeds has the property `AlongAt q r`. -/
theorem alongAt_seedSpace {q : ℕ} (hq : q.Prime) (r : ℕ) {g : Series} (hg : g ∈ seedSpace) :
    AlongAt q r g := by
  induction hg using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d, hd, b, rfl⟩ := h
    exact alongAt_gen hq r hd b
  | zero => exact ⟨1, 1, 0, Nat.one_pos, Nat.one_pos, 0, fun _ _ _ _ _ => by simp⟩
  | add x y _ _ hx hy => exact alongAt_add hx hy
  | smul c x _ hx => exact alongAt_smul c hx

/-! ### Independence of the characters `n ↦ η^n` -/

/-- If `∑_i c_i (η_i^n - 1) = 0` for every `n`, the `η_i` are distinct and different from `1`, then all `c_i`
are zero. -/
theorem separate {ι : Type} (J : Finset ι) (η c : ι → K) (inj : Set.InjOn η J) (ne : ∀ i ∈ J, η i ≠ 1)
    (h : ∀ n : ℕ, ∑ i ∈ J, c i * (η i ^ n - 1) = 0) : ∀ i ∈ J, c i = 0 := by
  have all (Q : Polynomial K) : ∑ i ∈ J, c i * (Q.eval (η i) - Q.eval 1) = 0 := by
    have e (i : ι) : c i * (Q.eval (η i) - Q.eval 1) =
        ∑ n ∈ range (Q.natDegree + 1), Q.coeff n * (c i * (η i ^ n - 1)) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [one_pow]; ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [← Finset.mul_sum, h n, mul_zero]
  intro i hi
  let Q : Polynomial K := (Polynomial.X - Polynomial.C 1) *
    ∏ j ∈ J.erase i, (Polynomial.X - Polynomial.C (η j))
  have one : Q.eval 1 = 0 := by simp [Q]
  have other (j : ι) (hj : j ∈ J) (hji : j ≠ i) : Q.eval (η j) = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩) (by simp), mul_zero]
  have this : Q.eval (η i) ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    · simpa [sub_ne_zero] using ne i hi
    · obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
      simpa [sub_ne_zero] using fun e : η i = η j => hji (inj hj hi e.symm)
  have sum := all Q
  rw [one, Finset.sum_eq_single_of_mem i hi fun j hj hji => by rw [other j hj hji, sub_zero, mul_zero],
    sub_zero] at sum
  exact (mul_eq_zero.mp sum).resolve_right this

/-! ### Lemma 16.7(2) -/

/-- The combination `∑_i c_i D_{a_i,k_i,η_i}` of the rotated differences. -/
def comb {ι : Type} [Fintype ι] (c η : ι → K) (k : ι → ℕ) (F : ι → Series) : Series :=
  ∑ i, c i • (PowerSeries.rescale (η i) (euler (k i) (F i)) - euler (k i) (F i))

theorem coeff_comb {ι : Type} [Fintype ι] (c η : ι → K) (k : ι → ℕ) (F : ι → Series) (n : ℕ) :
    PowerSeries.coeff n (comb c η k F) =
      ∑ i, c i * (η i ^ n - 1) * ((n : K) ^ k i * PowerSeries.coeff n (F i)) := by
  rw [comb, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_rescale, coeffEuler, eulerLet, smul_eq_mul]
  ring

/-- Every positive integer is congruent modulo `p^e` to `p^s r` with `r` prime to every prime of `S`. -/
theorem exists_representative (hs : PrimeSet S) (p : S) (e n : ℕ) (hn : 0 < n) :
    ∃ s r : ℕ, 0 < r ∧ (∀ x : S, ¬ x.val ∣ r) ∧ p.val ^ s * r ≡ n [MOD p.val ^ e] := by
  have pp := hs _ p.property
  obtain ⟨s, r₀, hr₀, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p.val pp.one_lt.ne'
  let M := ∏ x ∈ (univ : Finset S).erase p, x.val
  have cop : Nat.Coprime (p.val ^ (e + 1)) M := by
    refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun x hx => ?_)
    exact (Nat.coprime_primes pp (hs _ x.property)).mpr
      fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h.symm)
  obtain ⟨r, h1, h2⟩ := Nat.chineseRemainder cop r₀ 1
  have hx (x : S) : ¬ x.val ∣ r := by
    intro d
    by_cases h : x = p
    · subst h
      have m : r ≡ r₀ [MOD x.val] := h1.of_dvd (dvd_pow_self _ e.succ_ne_zero)
      exact hr₀ (Nat.modEq_zero_iff_dvd.1 (m.symm.trans (Nat.modEq_zero_iff_dvd.2 d)))
    · have m : r ≡ 1 [MOD x.val] :=
        h2.of_dvd (Finset.dvd_prod_of_mem (fun y : S => y.val) (Finset.mem_erase.mpr ⟨h, mem_univ x⟩))
      exact (hs _ x.property).one_lt.ne'
        (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 (m.symm.trans (Nat.modEq_zero_iff_dvd.2 d))))
  refine ⟨s, r, Nat.pos_of_ne_zero fun h => hx p (h ▸ dvd_zero _), hx, ?_⟩
  exact (h1.of_dvd (pow_dvd_pow _ e.le_succ)).mul_left _

/-- **Lemma 16.7(2)** (Rotated differences; label `rotdiff`), in terms of coefficients: if
`∑_i c_i D_{a_i,k_i,η_i}` is rational, all `c_i` are zero. -/
theorem coefficients_zero (hs : PrimeSet S) (p q : S) (hpq : p ≠ q) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (e : ℕ) (η : ι → K) (hη : ∀ i, η i ^ (p.val ^ e) = 1)
    (hη1 : ∀ i, η i ≠ 1) (hinj : Function.Injective fun i => (a i, k i, η i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (c : ι → K) (hr : comb c η k F ∈ rational) : ∀ i, c i = 0 := by
  have pq : q.val.Prime := hs _ q.property
  have pp : p.val.Prime := hs _ p.property
  have hA : ∀ i, AllowedRHS
      (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i)) := by
    intro i
    rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i) =
      RotDiffTwo.geom from hF i]
    exact CandidateI.RotDiff.allowed_geom
  have memF : comb c η k F ∈ family hs := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((familyIff hs _).2 (CandidateI.RotDiff.rotdiff_solution hs p (fun _ => 1) (a i) (k i) e (hη i) (hz i)
      (hA i)))
  have hseed := rationalInFamily ((familyIff hs _).1 memF) hr
  have upos : 0 < (p.val ^ e).totient := Nat.totient_pos.2 (pow_pos pp.pos e)
  have Mpos : 0 < ∏ s : S, s.val := Finset.prod_pos fun s _ => (hs _ s.property).pos
  have hcop : Nat.Coprime q.val (p.val ^ e) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes pq pp).2 fun h => hpq (Subtype.ext h).symm)
  -- the coefficients of `X^{k₀}` for one exponent `k₀`, one `a₀` and one index `p^s r`
  have vanish (k₀ a₀ : ℕ) (s r : ℕ) (hr0 : 0 < r) (hrS : ∀ x : S, ¬ x.val ∣ r) :
      ∑ i ∈ (univ.filter fun i => k i = k₀).filter fun i => a i = a₀,
        c i * (η i ^ (p.val ^ s * r) - 1) = 0 := by
    obtain ⟨U, T, H, hU, hT, R, hR⟩ := alongAt_seedSpace pq (p.val ^ s * r) hseed
    set u := (p.val ^ e).totient with hu
    set M := ∏ s : S, s.val with hM
    have hR' := alongAt_mono hR u 1 upos
    rw [mul_one] at hR'
    set T' := T * (M * p.val ^ e) with hT'
    have T'pos : 0 < T' := Nat.mul_pos hT (Nat.mul_pos Mpos (pow_pos pp.pos e))
    have qmod : ∀ h, q.val ^ (U * u * h) ≡ 1 [MOD p.val ^ e] := by
      intro h
      have := (Nat.ModEq.pow_totient hcop).pow (U * h)
      rw [one_pow, ← pow_mul] at this
      rwa [show U * u * h = u * (U * h) by ring]
    have hNS : ∀ N, N ≡ r [MOD T'] → ∀ x : S, ¬ x.val ∣ N := by
      intro N hmod x hxN
      have h1 : N ≡ r [MOD M] := (hmod.of_mul_left T).of_mul_right _
      have h2 : N ≡ r [MOD x.val] := h1.of_dvd (Finset.dvd_prod_of_mem _ (mem_univ x))
      exact hrS x (Nat.modEq_zero_iff_dvd.1 (h2.symm.trans (Nat.modEq_zero_iff_dvd.2 hxN)))
    -- the coefficient identity along `n = q^{U u h} p^s N`
    have hcoeff : ∀ h ≥ H, ∀ N, 0 < N → N ≡ r [MOD T'] →
        R.eval ((q.val ^ (U * u * h) * (p.val ^ s * N) : ℕ) : K) =
          ∑ i, c i * (η i ^ (p.val ^ s * r) - 1) *
            (((q.val ^ (U * u * h) * (p.val ^ s * N) : ℕ) : K) ^ k i *
              (weight (a i) s (U * u * h) : K)) := by
      intro h hh N hN hmod
      have hM0 : 0 < p.val ^ s * N := Nat.mul_pos (pow_pos pp.pos s) hN
      rw [← hR' h hh (p.val ^ s * N) hM0 ((hmod.of_mul_right _).mul_left _), coeff_comb]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hηn : η i ^ (q.val ^ (U * u * h) * (p.val ^ s * N)) = η i ^ (p.val ^ s * r) := by
        have hm : q.val ^ (U * u * h) * (p.val ^ s * N) ≡ 1 * (p.val ^ s * r) [MOD p.val ^ e] :=
          (qmod h).mul (((hmod.of_mul_left T).of_mul_left M).mul_left _)
        rw [CandidateI.RotDiff.pow_modEq (hη i) hm, one_mul]
      have hidx : q.val ^ (U * u * h) * (p.val ^ s * N) = p.val ^ s * (q.val ^ (U * u * h) * N) := by
        ring
      rw [hηn, hidx, coeff_F hs p q hpq (a i) (hz i) (hF i) hN (hNS N hmod) s (U * u * h)]
    -- for each `h ≥ H`, `R` is an explicit polynomial
    have hpoly : ∀ h ≥ H, R = ∑ i, Polynomial.C (c i * (η i ^ (p.val ^ s * r) - 1) *
        (weight (a i) s (U * u * h) : K)) * Polynomial.X ^ k i := by
      intro h hh
      apply Polynomial.eq_of_infinite_eval_eq
      let f : ℕ → K := fun t => ((q.val ^ (U * u * h) * (p.val ^ s * (r + T' * t)) : ℕ) : K)
      have finj : Function.Injective f := by
        intro t₁ t₂ ht
        have h1 := Nat.cast_injective ht
        have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos pq.pos _) h1
        have h2' := Nat.eq_of_mul_eq_mul_left (pow_pos pp.pos _) h2
        have h3 : T' * t₁ = T' * t₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left T'pos h3
      refine Set.infinite_of_injective_forall_mem finj fun t => ?_
      have hmod : r + T' * t ≡ r [MOD T'] := by
        show (r + T' * t) % T' = r % T'
        exact Nat.add_mul_mod_self_left r T' t
      show R.eval (f t) = _
      rw [hcoeff h hh _ (by omega) hmod, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    -- extract the exponent `k₀` and group by `a`
    set J := univ.filter fun i => k i = k₀ with hJ
    let x : ℕ → K := fun b => ∑ i ∈ J.filter fun i => a i = b, c i * (η i ^ (p.val ^ s * r) - 1)
    have hconst : ∀ h ≥ H, ∑ b ∈ J.image a, x b * (weight b s (U * u * h) : K) = R.coeff k₀ := by
      intro h hh
      have e1 : R.coeff k₀ =
          ∑ i ∈ J, c i * (η i ^ (p.val ^ s * r) - 1) * (weight (a i) s (U * u * h) : K) := by
        rw [hpoly h hh, Polynomial.finsetSum_coeff, hJ, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hk : k i = k₀
        · rw [ite_eq_left hk, ite_eq_left hk.symm]
        · rw [ite_eq_right hk, ite_eq_right fun h => hk h.symm]
      rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := a) (t := J.image a)
        fun i hi => Finset.mem_image_of_mem a hi]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    have Upos : 0 < U * u := Nat.mul_pos hU upos
    have hzero : ∑ b ∈ J.image a, Polynomial.C (x b) * weightPoly (U * u) b s -
        Polynomial.C (R.coeff k₀) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have ginj : Function.Injective fun t : ℕ => ((H + t : ℕ) : K) :=
        fun t₁ t₂ ht => by have := Nat.cast_injective ht; omega
      refine Set.infinite_of_injective_forall_mem ginj fun t => ?_
      show Polynomial.IsRoot _ _
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_C,
        ← hconst (H + t) (by omega), sub_eq_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, weightPoly_eval]
    have positive (b : ℕ) (hb : b ∈ J.image a) : 0 < b := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact ha i
    by_cases hb : a₀ ∈ J.image a
    · exact RotDiffTwo.coeff_zero_of_degrees (J.image a) (fun b => weightPoly (U * u) b s) (fun b => b + s)
        (fun b _ b' _ h => Nat.add_right_cancel h) (fun b hb => weightPoly_natDegree Upos (positive b hb) s)
        (fun b hb => Polynomial.leadingCoeff_ne_zero.2 fun h0 => by
          have := weightPoly_natDegree Upos (positive b hb) s
          rw [h0, Polynomial.natDegree_zero] at this
          have := positive b hb
          omega)
        (fun b hb => Nat.add_pos_left (positive b hb) s) x (R.coeff k₀) (sub_eq_zero.1 hzero) a₀ hb
    · have none : ∀ i ∈ J, ¬ a i = a₀ := fun i hi h => hb (h ▸ Finset.mem_image_of_mem a hi)
      rw [Finset.filter_eq_empty_iff.mpr none]
      exact Finset.sum_empty
  -- all indices, then separation of the roots
  intro i₀
  refine separate ((univ.filter fun i => k i = k i₀).filter fun i => a i = a i₀) η c ?_
    (fun i _ => hη1 i) (fun n => ?_) i₀ (by simp)
  · intro i hi j hj hij
    have h1 := Finset.mem_filter.mp hi
    have h2 := Finset.mem_filter.mp hj
    have k1 := (Finset.mem_filter.mp h1.1).2
    have k2 := (Finset.mem_filter.mp h2.1).2
    exact hinj (Prod.ext (h1.2.trans h2.2.symm) (Prod.ext (k1.trans k2.symm) hij))
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨s, r, r0, rS, mod⟩ := exists_representative hs p e n hn
      rw [← vanish (k i₀) (a i₀) s r r0 rS]
      exact Finset.sum_congr rfl fun i _ => by rw [CandidateI.RotDiff.pow_modEq (hη i) mod]

/-- **Lemma 16.7(2)** (Rotated differences; label `rotdiff`). Let `p ≠ q` be primes of the alphabet `S`, let
`F_i(0) = 0` and `(1 - ∑_{s ∈ S} V_s)^{a_i} F_i = z/(1-z)` with `a_i ≥ 1`, and let `η_i ≠ 1` with
`η_i^{p^e} = 1`. If the triples `(a_i, k_i, η_i)` are distinct, the classes modulo rational functions of the
series `D_i(z) = (θ^{k_i} F_i)(η_i z) - (θ^{k_i} F_i)(z)` are linearly independent over `K`.

Difference: the article has `S = {2, 3, 5}`, all pairs of a finite set and all roots of a finite set; here the
triples are any finite set. -/
theorem rotdiff_two (hs : PrimeSet S) (p q : S) (hpq : p ≠ q) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (e : ℕ) (η : ι → K) (hη : ∀ i, η i ^ (p.val ^ e) = 1)
    (hη1 : ∀ i, η i ≠ 1) (hinj : Function.Injective fun i => (a i, k i, η i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom) :
    LinearIndependent K fun i =>
      cl (PowerSeries.rescale (η i) (euler (k i) (F i)) - euler (k i) (F i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine coefficients_zero hs p q hpq a k ha e η hη hη1 hinj F hz hF c ?_
  refine (Submodule.Quotient.mk_eq_zero rational).mp ?_
  change cl (comb c η k F) = 0
  rw [comb, map_sum]
  simpa only [map_smul] using hc

end
end CandidateI.Orbits.RotDiff
