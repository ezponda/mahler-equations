import CandidateI.MovedPointsRoots
import CandidateI.Orbits.LocalRoots
import CandidateI.Orbits.MovedJoint

/-!
# Corollaries 16.8(2) and 16.9 of Article I at 2-adic points

The alphabet is `{2, 3, 5}` and `w` is the place of `ℚ` over `2`; a 2-adic realization is an embedding `φ` of
`K` in the completed algebraic closure at `w`.

* `movedpoints_two`: Corollary 16.8(2). For `c ∈ ℚ` with `0 < |c|_2 < 1` and a root of unity `ζ ≠ ±1` whose
  order is divisible by `4` or of the form `2^A 3^B 5^C`, `f(cζ)` is transcendental.
* `movedjoint_two`: Corollary 16.9, second assertion. If `ζ` has order `2^A n'` with `n'` odd and `A ≥ 2`, the
  values `(θ^{k_i} F_{a_i})(cζ)` of `t` distinct pairs have transcendence degree at least `t (1 - 2^{1-A})`.
* `movedjoint_two_independent`: they are algebraically independent when `t < 2^{A-1}`.

The automorphisms come from `CandidateI.Orbits.LocalRoots.exists_local`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto NumberField
open scoped Classical

namespace CandidateI.Orbits.MovedTwoAdic
noncomputable section

/-- The alphabet `{2, 3, 5}` of the article. -/
def alphabet : Alphabet := {2, 3, 5}

theorem primes : PrimeSet alphabet := by
  intro p hp
  simp only [alphabet, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

def two : alphabet := ⟨2, by simp [alphabet]⟩
def three : alphabet := ⟨3, by simp [alphabet]⟩
def five : alphabet := ⟨5, by simp [alphabet]⟩

theorem cases (j : alphabet) : j = two ∨ j = three ∨ j = five := by
  have h := j.2
  simp only [alphabet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

/-- A root of unity of order `a b`, with `a` and `b` coprime, is a product of roots of orders `a` and `b`. -/
theorem exists_factors {ζ : K} {a b : ℕ} (cop : a.Coprime b) (h : IsPrimitiveRoot ζ (a * b)) :
    ∃ ζ₁ ζ₂ : K, ζ = ζ₁ * ζ₂ ∧ IsPrimitiveRoot ζ₁ a ∧ IsPrimitiveRoot ζ₂ b := by
  obtain ⟨i, i₁, i₂⟩ := Nat.chineseRemainder cop 1 0
  obtain ⟨j, j₁, j₂⟩ := Nat.chineseRemainder cop 0 1
  have sum : i + j ≡ 1 [MOD a * b] :=
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨by simpa using i₁.add j₁, by simpa using i₂.add j₂⟩
  have ib : b ∣ i := Nat.modEq_zero_iff_dvd.mp i₂
  have ja : a ∣ j := Nat.modEq_zero_iff_dvd.mp j₁
  have ia : i.Coprime a := i₁.gcd_eq.trans (Nat.gcd_one_left a)
  have jb : j.Coprime b := j₂.gcd_eq.trans (Nat.gcd_one_left b)
  refine ⟨ζ ^ i, ζ ^ j, ?_, ⟨?_, fun m hm => ?_⟩, ⟨?_, fun m hm => ?_⟩⟩
  · rw [← pow_add, LocalRoots.pow_congr h.pow_eq_one sum, pow_one]
  · rw [← pow_mul]
    exact (h.pow_eq_one_iff_dvd _).mpr (by rw [mul_comm i a]; exact Nat.mul_dvd_mul_left a ib)
  · rw [← pow_mul] at hm
    have d := (Dvd.intro b rfl : a ∣ a * b).trans ((h.pow_eq_one_iff_dvd _).mp hm)
    exact ia.symm.dvd_of_dvd_mul_left d
  · rw [← pow_mul]
    exact (h.pow_eq_one_iff_dvd _).mpr (Nat.mul_dvd_mul_right ja b)
  · rw [← pow_mul] at hm
    have d := (Dvd.intro_left a rfl : b ∣ a * b).trans ((h.pow_eq_one_iff_dvd _).mp hm)
    exact jb.symm.dvd_of_dvd_mul_left d

/-- `-1 = ζ^(2^(A-1))` for `ζ` of order `2^A`, `A ≥ 1`. -/
theorem half_power {ζ : K} {A : ℕ} (hA : 0 < A) (h : IsPrimitiveRoot ζ (2 ^ A)) :
    ζ ^ 2 ^ (A - 1) = -1 := by
  have sq : (ζ ^ 2 ^ (A - 1)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hA, h.pow_eq_one]
  rcases sq_eq_one_iff.mp sq with e | e
  · exfalso
    have d := (h.pow_eq_one_iff_dvd _).mp e
    have := Nat.le_of_dvd (pow_pos two_pos _) d
    exact absurd this (not_le.mpr (Nat.pow_lt_pow_right one_lt_two (Nat.sub_lt hA one_pos)))
  · exact e

section Automorphisms
variable (w : FinitePlace ℚ) (h2 : w 2 < 1) (φ : K →+* I4Descenso.FiniteEvaluationField w)
include h2

/-- If the order of `ζ` is divisible by `4`, a continuous endomorphism maps `ζ` to `-ζ`; if the order is
`2^A n'`, `n'` odd, it maps `ζ` to `ζ₁^(2s) ζ` for every `s`, where `ζ₁` has order `2^A`. -/
theorem exists_even {ζ₁ ζ₂ : K} {A n : ℕ} (h₁ : ζ₁ ^ 2 ^ A = 1) (h₂ : ζ₂ ^ n = 1) (hn : ¬ 2 ∣ n) (s : ℕ) :
    ∃ τ : I4Descenso.FiniteEvaluationField w →+* I4Descenso.FiniteEvaluationField w, Continuous τ ∧
      τ (φ (ζ₁ * ζ₂)) = φ (ζ₁ ^ (2 * s)) * φ (ζ₁ * ζ₂) := by
  have cop : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn
  obtain ⟨τ, cont, eq⟩ := LocalRoots.exists_local w Nat.prime_two (by exact_mod_cast h2) φ h₁ h₂ hn
    (2 * s + 1) n.totient (by simp)
  refine ⟨τ, cont, eq.trans ?_⟩
  rw [LocalRoots.pow_congr h₂ (Nat.ModEq.pow_totient cop), pow_one, ← map_mul, pow_succ, mul_assoc]

/-- **The automorphisms in the proof of Corollary 16.8(2).** If `ζ ≠ ±1` has order `N` divisible by `4` or of
the form `2^A 3^B 5^C`, some continuous endomorphism multiplies `ζ` by a root of unity `ξ ≠ 1` whose order is
a power of `2`, `3` or `5`. -/
theorem exists_moving {ζ : K} {N : ℕ} (N0 : 0 < N) (hN : IsPrimitiveRoot ζ N) (ne : ζ ≠ 1) (ne' : ζ ≠ -1)
    (order : 4 ∣ N ∨ ∃ A B C : ℕ, N = 2 ^ A * 3 ^ B * 5 ^ C) :
    ∃ (p : ℕ) (_ : p = 2 ∨ p = 3 ∨ p = 5) (e : ℕ) (ξ : K)
      (τ : I4Descenso.FiniteEvaluationField w →+* I4Descenso.FiniteEvaluationField w),
      ξ ^ p ^ e = 1 ∧ ξ ≠ 1 ∧ Continuous τ ∧ τ (φ ζ) = φ ξ * φ ζ := by
  obtain ⟨A, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0.ne' 2 (by norm_num)
  have cop2 : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn
  obtain ⟨ζ₁, ζ₂, rfl, p₁, p₂⟩ := exists_factors (cop2.pow_left A) hN
  by_cases hA : 2 ≤ A
  · -- the case of an order divisible by `4`
    obtain ⟨τ, cont, eq⟩ := exists_even w h2 φ p₁.pow_eq_one p₂.pow_eq_one hn (2 ^ (A - 2))
    refine ⟨2, Or.inl rfl, 1, -1, τ, by norm_num, by norm_num, cont, ?_⟩
    have e : 2 * 2 ^ (A - 2) = 2 ^ (A - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [eq, e, half_power (by omega) p₁]
  · -- here the order is `2^A 3^B 5^C` with `A ≤ 1`
    have hA' : A ≤ 1 := by omega
    have form : ∃ B C : ℕ, n = 3 ^ B * 5 ^ C := by
      rcases order with h4 | ⟨A', B, C, h⟩
      · exfalso
        have h22 : 2 * 2 ∣ 2 ^ A * n := h4
        interval_cases A
        · rw [pow_zero, one_mul] at h22
          exact hn ((Dvd.intro 2 rfl : 2 ∣ 2 * 2).trans h22)
        · rw [pow_one] at h22
          exact hn (Nat.dvd_of_mul_dvd_mul_left two_pos h22)
      · refine ⟨B, C, ?_⟩
        have c3 : Nat.Coprime (2 ^ A) (3 ^ B * 5 ^ C) :=
          Nat.Coprime.pow_left A (Nat.Coprime.mul_right (Nat.Coprime.pow_right B (by norm_num))
            (Nat.Coprime.pow_right C (by norm_num)))
        have c3' : Nat.Coprime (2 ^ A') (3 ^ B * 5 ^ C) :=
          Nat.Coprime.pow_left A' (Nat.Coprime.mul_right (Nat.Coprime.pow_right B (by norm_num))
            (Nat.Coprime.pow_right C (by norm_num)))
        rw [mul_assoc] at h
        apply Nat.dvd_antisymm
        · exact (cop2.symm.pow_right A').dvd_of_dvd_mul_left (h ▸ Dvd.intro_left _ rfl)
        · exact c3.symm.dvd_of_dvd_mul_left (h ▸ Dvd.intro_left _ rfl)
    obtain ⟨B, C, rfl⟩ := form
    have local' (t : ℕ) : ∃ τ : I4Descenso.FiniteEvaluationField w →+* I4Descenso.FiniteEvaluationField w, Continuous τ ∧
        τ (φ (ζ₁ * ζ₂)) = φ (ζ₂ ^ (2 ^ t - 1)) * φ (ζ₁ * ζ₂) := by
      obtain ⟨τ, cont, eq⟩ := LocalRoots.exists_local w Nat.prime_two (by exact_mod_cast h2) φ
        p₁.pow_eq_one p₂.pow_eq_one hn 1 t (by norm_num)
      refine ⟨τ, cont, eq.trans ?_⟩
      rw [← map_mul, pow_one, ← mul_assoc, mul_comm (ζ₂ ^ _), mul_assoc, ← pow_succ,
        Nat.sub_add_cancel Nat.one_le_two_pow]
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · -- order `2^A 3^B`: the Frobenius multiplies by the odd part
      rw [pow_zero, mul_one] at p₂
      obtain ⟨τ, cont, eq⟩ := local' 1
      refine ⟨3, Or.inr (Or.inl rfl), B, ζ₂, τ, p₂.pow_eq_one, fun h => ?_, cont, ?_⟩
      · subst h
        have B0 : 3 ^ B = 1 := Nat.dvd_one.mp (p₂.dvd_of_pow_eq_one 1 (one_pow 1))
        rw [mul_one] at ne ne'
        have sq : ζ₁ ^ 2 = 1 := by
          have h := p₁.pow_eq_one
          interval_cases A
          · rw [pow_zero, pow_one] at h
            rw [h, one_pow]
          · rwa [pow_one] at h
        rcases sq_eq_one_iff.mp sq with e | e
        · exact ne e
        · exact ne' e
      · rw [eq]
        norm_num
    · -- `C ≥ 1`: the power `2·3^B` of the Frobenius
      have mod3 : 2 ^ (2 * 3 ^ B) ≡ 1 [MOD 3 ^ B] := by
        have h := Nat.ModEq.pow_totient (show Nat.Coprime 2 (3 ^ (B + 1)) from
          Nat.Coprime.pow_right _ (by norm_num))
        rw [Nat.totient_prime_pow_succ Nat.prime_three, mul_comm] at h
        exact h.of_dvd (pow_dvd_pow 3 B.le_succ)
      have mod5 : ¬ 5 ∣ 2 ^ (2 * 3 ^ B) - 1 := by
        obtain ⟨m, hm⟩ : Odd (3 ^ B) := Odd.pow (by decide)
        have e : 2 ^ (2 * 3 ^ B) ≡ 4 [MOD 5] := by
          rw [hm, show 2 * (2 * m + 1) = 4 * m + 2 by ring, pow_add, pow_mul]
          have h16 : (2 ^ 4) ^ m ≡ 1 ^ m [MOD 5] := Nat.ModEq.pow m (by decide)
          have h := h16.mul_right (2 ^ 2)
          rw [one_pow, one_mul] at h
          exact h
        intro d
        have z : 1 ≡ 2 ^ (2 * 3 ^ B) [MOD 5] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr d
        exact absurd (z.trans e) (by decide)
      obtain ⟨τ, cont, eq⟩ := local' (2 * 3 ^ B)
      refine ⟨5, Or.inr (Or.inr rfl), C, ζ₂ ^ (2 ^ (2 * 3 ^ B) - 1), τ, ?_, fun h => ?_, cont, eq⟩
      · rw [← pow_mul]
        exact (p₂.pow_eq_one_iff_dvd _).mpr
          (Nat.mul_dvd_mul_right ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp mod3.symm) _)
      · have d := (p₂.pow_eq_one_iff_dvd _).mp h
        exact mod5 (((dvd_pow_self 5 hC.ne').trans (Dvd.intro_left _ rfl)).trans d)

end Automorphisms

section Points
variable (w : FinitePlace ℚ) (φ : K →+* I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ))

theorem norm_rat (c : ℚ) : ‖φ (c : K)‖ = w c := by
  have e : φ (c : K) = I4Descenso.finiteInclusion w (I4Descenso.completionEmbedding (.inr w) c) := by
    rw [← eq_ratCast (algebraMap ℚ K) c]
    exact DFunLike.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ K))
      ((I4Descenso.finiteInclusion w).comp (I4Descenso.completionEmbedding (.inr w)))) c
  rw [e]
  exact LocalFields.norm_embedding w c

/-- The point `c ζ` is contracting at `w` and a continuous endomorphism multiplies it as it multiplies `ζ`. -/
theorem point_norm {c : ℚ} (hc : w c < 1) {ζ : K} {N : ℕ} (N0 : 0 < N) (hN : ζ ^ N = 1) :
    ‖φ ((c : K) * ζ)‖ < 1 := by
  rw [map_mul, norm_mul, norm_rat, MovedPoints.norm_root N0 (by rw [← map_pow, hN, map_one]), mul_one]
  exact hc

theorem point_moved (c : ℚ) {ζ : K} {ξ : I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ)}
    (τ : I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ) →+*
      I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ)) (h : τ (φ ζ) = ξ * φ ζ) :
    τ (φ ((c : K) * ζ)) = ξ * φ ((c : K) * ζ) := by
  let _ : CharZero (I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ)) :=
    charZero_of_injective_ringHom φ.injective
  rw [map_mul, map_mul, h, map_ratCast φ, map_ratCast τ, mul_left_comm]

variable {ι : Type} [Fintype ι] (a k : ι → ℕ) (ha : ∀ i, 0 < a i)
  (hinj : Function.Injective fun i => (a i, k i)) (F : ι → Series)
  (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
  (hF : ∀ i, applyOp alphabet ((1 - ∑ s : alphabet, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
include ha hinj hz hF

/-- **Corollary 16.8(2)** (label `movedpoints`). Let `c ∈ ℚ`, `0 < |c|_2 < 1`, and let `ζ ≠ ±1` be a root of
unity whose order `N` is divisible by `4` or of the form `2^A 3^B 5^C`. In every 2-adic realization `φ`, the
value at `c ζ` of a nonzero rational combination `f` of the series `θ^{k_i} F_{a_i}`, `a_i ≥ 1`, is
transcendental. -/
theorem movedpoints_two (h2 : w 2 < 1) (r : ι → ℚ) (hr : ∃ i, r i ≠ 0) {c : ℚ} (c0 : c ≠ 0) (hc : w c < 1)
    {ζ : K} {N : ℕ} (N0 : 0 < N) (hN : IsPrimitiveRoot ζ N) (ne : ζ ≠ 1) (ne' : ζ ≠ -1)
    (order : 4 ∣ N ∨ ∃ A B C : ℕ, N = 2 ^ A * 3 ^ B * 5 ^ C) :
    letI : CharZero (I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ)) :=
      charZero_of_injective_ringHom φ.injective
    Transcendental ℚ (values51 φ ((c : K) * ζ)
      (fun _ : Unit => Moved.comb (fun i => (r i : K)) k F) ()) := by
  obtain ⟨p, hp, e, ξ, τ, h1, h3, cont, eq⟩ := exists_moving w h2 φ N0 hN ne ne' order
  have nz : (c : K) * ζ ≠ 0 := mul_ne_zero (by exact_mod_cast c0) (hN.ne_zero N0.ne')
  have lt := point_norm w φ hc N0 hN.pow_eq_one
  have moved := point_moved w φ c τ eq
  rcases hp with rfl | rfl | rfl
  · exact MovedPoints.movedpoints_one (E := ℚ) primes two three five cases (by decide) a k ha hinj F hz hF
      r hr (.inr w) φ τ cont nz lt e h1 h3 moved
  · exact MovedPoints.movedpoints_one (E := ℚ) primes three two five
      (fun j => (cases j).elim (fun h => Or.inr (Or.inl h)) fun h => h.elim Or.inl fun h => Or.inr (Or.inr h))
      (by decide) a k ha hinj F hz hF r hr (.inr w) φ τ cont nz lt e h1 h3 moved
  · exact MovedPoints.movedpoints_one (E := ℚ) primes five two three
      (fun j => (cases j).elim (fun h => Or.inr (Or.inl h)) fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)
      (by decide) a k ha hinj F hz hF r hr (.inr w) φ τ cont nz lt e h1 h3 moved

omit [Fintype ι] ha hinj hz hF in
/-- The `2^(A-1) - 1` automorphisms in the proof of Corollary 16.9: they multiply `c ζ` by the nontrivial roots
of unity of order dividing `2^(A-1)`. -/
theorem exists_family (h2 : w 2 < 1) (c : ℚ) {ζ : K} {A n : ℕ} (hn : ¬ 2 ∣ n)
    (hN : IsPrimitiveRoot ζ (2 ^ A * n)) :
    ∃ (σ : Fin (2 ^ (A - 1) - 1) → I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ) →+*
        I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ))
      (ξ : Fin (2 ^ (A - 1) - 1) → I4Descenso.evaluationField (.inr w : I4Descenso.Place ℚ)),
      (∀ j, Continuous (σ j)) ∧ (∀ j, ξ j ^ 2 ^ A = 1) ∧ (∀ j, ξ j ≠ 1) ∧ Function.Injective ξ ∧
        ∀ j, σ j (φ ((c : K) * ζ)) = ξ j * φ ((c : K) * ζ) := by
  have cop : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn
  obtain ⟨ζ₁, ζ₂, rfl, p₁, p₂⟩ := exists_factors (cop.pow_left A) hN
  have small (j : Fin (2 ^ (A - 1) - 1)) : 2 * (j.val + 1) < 2 ^ A := by
    have hj := j.2
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · simp at hj
    · have e : 2 ^ A = 2 * 2 ^ (A - 1) := by rw [← pow_succ', Nat.sub_add_cancel hA]
      omega
  choose σ cont eq using fun j : Fin (2 ^ (A - 1) - 1) =>
    exists_even w h2 φ p₁.pow_eq_one p₂.pow_eq_one hn (j.val + 1)
  refine ⟨σ, fun j => φ (ζ₁ ^ (2 * (j.val + 1))), cont, fun j => ?_, fun j h => ?_, fun i j h => ?_,
    fun j => point_moved w φ c (σ j) (eq j)⟩
  · rw [← map_pow, ← pow_mul, mul_comm (2 * _), pow_mul, p₁.pow_eq_one, one_pow, map_one]
  · have h' : ζ₁ ^ (2 * (j.val + 1)) = 1 := φ.injective ((h : φ (ζ₁ ^ (2 * (j.val + 1))) = 1).trans (map_one φ).symm)
    have d := Nat.le_of_dvd (by omega) ((p₁.pow_eq_one_iff_dvd _).mp h')
    exact absurd (small j) (not_lt.mpr d)
  · have h' := p₁.pow_inj (small i) (small j) (φ.injective h)
    exact Fin.ext (by omega)

/-- **Corollary 16.9** (label `movedjoint`), second assertion. Let `ζ` have order `2^A n'` with `n'` odd and
`A ≥ 2`, and `c ∈ ℚ` with `0 < |c|_2 < 1`. In every 2-adic realization, for `t` distinct pairs `(a_i, k_i)`,
`a_i ≥ 1`, the transcendence degree `d` of the values `(θ^{k_i} F_{a_i})(c ζ)` over `K` is at least
`t (1 - 2^{1-A})`, written here as `(2^{A-1} - 1) t ≤ 2^{A-1} d`.

Difference: `A ≥ 2` is not needed for the inequality, which is empty for `A ≤ 1`. -/
theorem movedjoint_two (h2 : w 2 < 1) {c : ℚ} (c0 : c ≠ 0) (hc : w c < 1) {ζ : K} {A n : ℕ} (hn : ¬ 2 ∣ n)
    (hN : IsPrimitiveRoot ζ (2 ^ A * n)) :
    letI := φ.toAlgebra
    (((2 ^ (A - 1) - 1) * Fintype.card ι : ℕ) : Cardinal) ≤ ((2 ^ (A - 1) : ℕ) : Cardinal) *
      Algebra.trdeg K (IntermediateField.adjoin K
        (Set.range (values51 φ ((c : K) * ζ) fun i => euler (k i) (F i)))) := by
  obtain ⟨σ, ξ, cont, h1, h3, inj, moved⟩ := exists_family w φ h2 c hn hN
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero 2)
  have N0 : 0 < 2 ^ A * n := Nat.mul_pos (pow_pos two_pos A) n0
  have nz : (c : K) * ζ ≠ 0 := mul_ne_zero (by exact_mod_cast c0) (hN.ne_zero N0.ne')
  have main := MovedJoint.movedjoint (E := ℚ) primes two three five cases (by decide) a k ha hinj F hz hF
    (.inr w) φ σ cont nz (point_norm w φ hc N0 hN.pow_eq_one) A ξ h1 h3 inj moved
  rw [Fintype.card_fin, Nat.sub_add_cancel Nat.one_le_two_pow] at main
  exact main

/-- **Corollary 16.9**, last clause: in the situation of `movedjoint_two` the values are algebraically
independent over `K` when `t < 2^{A-1}`. -/
theorem movedjoint_two_independent (h2 : w 2 < 1) {c : ℚ} (c0 : c ≠ 0) (hc : w c < 1) {ζ : K} {A n : ℕ}
    (hn : ¬ 2 ∣ n) (hN : IsPrimitiveRoot ζ (2 ^ A * n)) (few : Fintype.card ι < 2 ^ (A - 1)) :
    letI := φ.toAlgebra
    AlgebraicIndependent K (values51 φ ((c : K) * ζ) fun i => euler (k i) (F i)) := by
  obtain ⟨σ, ξ, cont, h1, h3, inj, moved⟩ := exists_family w φ h2 c hn hN
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero 2)
  have N0 : 0 < 2 ^ A * n := Nat.mul_pos (pow_pos two_pos A) n0
  have nz : (c : K) * ζ ≠ 0 := mul_ne_zero (by exact_mod_cast c0) (hN.ne_zero N0.ne')
  exact MovedJoint.movedjoint_independent (E := ℚ) primes two three five cases (by decide)
    (by rw [Fintype.card_fin, Nat.sub_add_cancel Nat.one_le_two_pow]; exact few) a k ha hinj F hz hF
    (.inr w) φ σ cont nz (point_norm w φ hc N0 hN.pow_eq_one) A ξ h1 h3 inj moved

end Points

end
end CandidateI.Orbits.MovedTwoAdic
