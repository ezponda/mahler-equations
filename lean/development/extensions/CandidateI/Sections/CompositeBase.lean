import ArticleOne.BWeights
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Article I, Section 15, "A composite base"

The bases `6, 5, 7` give the weight `min(ν_2, ν_3) ν_5 ν_7`.

* `val_six`: `ν_6 = min(ν_2, ν_3)`.
* `composite_coprime`: the weight has the form (W) for the pairwise coprime bases `5, 6, 7`, with `M = b = 1`.
* `composite_not_prime`: it does not have the form (W) for any finite set `S` of primes, for any `M`, `b` and any degree.
No external input is used.
-/

set_option autoImplicit false
open ArticleI MvPolynomial
open scoped Classical

namespace CandidateI.Sections
noncomputable section

abbrev basesThree : Alphabet := {5, 6, 7}

/-- The weight `min(ν_2, ν_3) ν_5 ν_7`. -/
def compositeWeight (n : ℕ) : ℕ :=
  min (padicValNat 2 n) (padicValNat 3 n) * padicValNat 5 n * padicValNat 7 n

theorem val_six {n : ℕ} (hn : n ≠ 0) : padicValNat 6 n = min (padicValNat 2 n) (padicValNat 3 n) := by
  refine eq_of_forall_le_iff fun k => ?_
  rw [le_min_iff, ← padicValNat_dvd_iff_le_of_ne_one (by norm_num) hn,
    ← padicValNat_dvd_iff_le_of_ne_one (by norm_num) hn, ← padicValNat_dvd_iff_le_of_ne_one (by norm_num) hn,
    show (6 : ℕ) = 2 * 3 from rfl, mul_pow]
  exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩, fun h =>
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow k k (by norm_num)) h.1 h.2⟩

/-- The weight has the form (W) over the pairwise coprime bases `5, 6, 7`. -/
theorem composite_coprime : (∀ g ∈ basesThree, ∀ h ∈ basesThree, g ≠ h → Nat.Coprime g h) ∧
    ∃ a : I6B.Weight basesThree 1 1 3, ∀ n, 1 ≤ n → a.seq n = compositeWeight n := by
  refine ⟨by decide, ⟨one_pos, one_pos, fun _ _ => X ⟨6, by simp⟩ * X ⟨5, by simp⟩ * X ⟨7, by simp⟩,
    fun _ _ => ?_⟩, fun n hn => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    have h := totalDegree_mul (X ⟨6, by simp⟩ : MvPolynomial basesThree K) (X ⟨5, by simp⟩)
    rw [totalDegree_X, totalDegree_X] at h
    rw [totalDegree_X]
    omega
  · have ne : n ≠ 0 := by omega
    unfold I6B.Weight.seq compositeWeight
    rw [ite_eq_right ne, ← val_six ne]
    simp only [map_mul, eval_X, I6B.ν]
    push_cast
    rfl

/-- **"A composite base"**: the weight `min(ν_2, ν_3) ν_5 ν_7` is outside the prime version of (W): it does
not have the form (W) for any finite set `S` of primes, whether or not `S` contains `2, 3, 5, 7`.
Uses: none. Difference: the print interpolates in two exponents; here the exponent of `2` is fixed and one variable
suffices. -/
theorem composite_not_prime {S : Alphabet} (hS : PrimeSet S) {M b D : ℕ} (a : I6B.Weight S M b D) :
    ¬ ∀ n, 1 ≤ n → a.seq n = compositeWeight n := by
  intro eq
  have f2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have f3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have f5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have f7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hM := a.indexPos
  have hb := a.maskPos
  let x : ℕ := padicValNat 3 M + 1
  let u : ℕ → ℕ := fun j => M * 2 ^ x * 3 ^ j * (5 * 7)
  have u0 (j : ℕ) : u j ≠ 0 := by positivity
  let c : ℕ → ℕ := fun g => padicValNat g M + x * padicValNat g 2 + (padicValNat g 5 + padicValNat g 7)
  have val (g : ℕ) (hg : g.Prime) (j : ℕ) : padicValNat g (u j) = c g + j * padicValNat g 3 := by
    have := Fact.mk hg
    have h1 : M * 2 ^ x ≠ 0 := by positivity
    have h2 : M * 2 ^ x * 3 ^ j ≠ 0 := by positivity
    simp only [u, c]
    rw [padicValNat.mul h2 (by norm_num), padicValNat.mul h1 (by positivity),
      padicValNat.mul hM.ne' (by positivity), padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.pow, padicValNat.pow]
    ring
  have valn (g : ℕ) (hg : g.Prime) (j : ℕ) :
      padicValNat g (u j ^ b) = b * (c g + j * padicValNat g 3) := by
    have := Fact.mk hg
    rw [padicValNat.pow, val g hg]
  have pr (g : S) : (g : ℕ).Prime := hS g.val g.property
  -- one polynomial for all these `n`
  let P := a.A ⟨0, hM⟩ fun _ => ⟨0, hb⟩
  have seq (j : ℕ) : a.seq (u j ^ b) =
      eval (fun g : S => ((b * (c g + j * padicValNat g 3) : ℕ) : K)) P := by
    have ne : u j ^ b ≠ 0 := pow_ne_zero _ (u0 j)
    have dvd : M ∣ u j ^ b :=
      dvd_pow (by simp only [u, mul_assoc]; exact dvd_mul_right _ _) hb.ne'
    have e (g : S) : I6B.ν (u j ^ b) g = b * (c g + j * padicValNat g 3) := valn g (pr g) j
    unfold I6B.Weight.seq
    rw [ite_eq_right ne]
    have e1 : (⟨u j ^ b % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨0, hM⟩ := Fin.ext (Nat.mod_eq_zero_of_dvd dvd)
    have e2 : (fun g : S => (⟨I6B.ν (u j ^ b) g % b, Nat.mod_lt _ hb⟩ : Fin b)) =
        fun _ => ⟨0, hb⟩ := funext fun g => Fin.ext (by
      change I6B.ν (u j ^ b) g % b = 0
      rw [e, Nat.mul_mod_right])
    rw [e1, e2]
    simp only [e, P]
  let line : S → Polynomial K := fun g =>
    Polynomial.C ((b * c g : ℕ) : K) + Polynomial.C ((b * padicValNat g 3 : ℕ) : K) * Polynomial.X
  let Q : Polynomial K := aeval line P
  have Qe (j : ℕ) : Q.eval (j : K) = a.seq (u j ^ b) := by
    have h : (Polynomial.evalRingHom (j : K)).comp (aeval line : MvPolynomial S K →ₐ[K] _).toRingHom =
        eval fun g : S => ((b * (c g + j * padicValNat g 3) : ℕ) : K) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro g
        simp only [line, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X,
          Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        push_cast
        ring
    rw [seq]
    exact congrArg (fun r : MvPolynomial S K →+* K => r P) h
  -- the values of the weight
  have n23 : padicValNat 2 3 = 0 := padicValNat_primes (by norm_num)
  have n25 : padicValNat 2 5 = 0 := padicValNat_primes (by norm_num)
  have n27 : padicValNat 2 7 = 0 := padicValNat_primes (by norm_num)
  have n32 : padicValNat 3 2 = 0 := padicValNat_primes (by norm_num)
  have n35 : padicValNat 3 5 = 0 := padicValNat_primes (by norm_num)
  have n37 : padicValNat 3 7 = 0 := padicValNat_primes (by norm_num)
  have n53 : padicValNat 5 3 = 0 := padicValNat_primes (by norm_num)
  have n73 : padicValNat 7 3 = 0 := padicValNat_primes (by norm_num)
  have c2 : c 2 = padicValNat 2 M + x := by
    simp only [c, n25, n27, padicValNat_self]
    ring
  have c3 : c 3 = padicValNat 3 M := by
    simp only [c, n32, n35, n37]
    ring
  let e : ℕ := b * c 5 * (b * c 7)
  have e0 : 0 < e := by
    have h5 : 1 ≤ c 5 := by
      simp only [c, padicValNat_self]
      omega
    have h7 : 1 ≤ c 7 := by
      simp only [c, padicValNat_self]
      omega
    positivity
  have weight (j : ℕ) : compositeWeight (u j ^ b) =
      min (b * (padicValNat 2 M + x)) (b * (padicValNat 3 M + j)) * e := by
    unfold compositeWeight
    rw [valn 2 f2.out, valn 3 f3.out, valn 5 f5.out, valn 7 f7.out, n23, n53, n73, padicValNat_self, c2, c3]
    simp only [mul_zero, add_zero, mul_one, e]
    ring
  have pos (j : ℕ) : 1 ≤ u j ^ b := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (u0 j))
  have const : Q = Polynomial.C ((b * (padicValNat 2 M + x) * e : ℕ) : K) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun j : ℕ => ((padicValNat 2 M + x + j : ℕ) : K)) (fun i j h => ?_) fun j => ?_)
    · have := Nat.cast_injective (R := K) h
      omega
    · change Q.eval _ = Polynomial.eval _ _
      rw [Qe, eq _ (pos _), weight, Polynomial.eval_C, min_eq_left (Nat.mul_le_mul_left _ (by omega))]
  have zero := Qe 0
  rw [const, Polynomial.eval_C, eq _ (pos _), weight,
    min_eq_right (Nat.mul_le_mul_left _ (by simp only [x]; omega))] at zero
  have h := Nat.eq_of_mul_eq_mul_left hb (Nat.eq_of_mul_eq_mul_right e0 (Nat.cast_injective (R := K) zero))
  simp only [x] at h
  omega

end
end CandidateI.Sections
