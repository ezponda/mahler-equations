import Core.Apps204

/-!
# The residual hypotheses for the test on zeros (Article II, page 2, label `main:zerotest`)

For the equation `F(z) = z/(1-z) + A(z) F(z^q) + B(z) F(z^{qℓ})` with `Ā = 1 - z` and `B̄(1) ≠ 0` this file
proves (R1), (R2) and (R3) of Section 1.2, as in the printed proof.

* (R1) and (R2) come from the cycle tests (H1) and (H2) at the simple fixed point `1`
  (`II175.h1`, `II175.h2`, Proposition 2.6 of the article).
* (R3) is the pole argument at `1` of the printed proof (`pole_argument`). The test (H3) is not used.

Extra letters `d ∈ I_c` do not enter (R1)-(R3), so they are allowed here.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II106 II174 II175 Polynomial

section Pole
variable {k : Type} [Field k] {q ℓ : ℕ}

theorem one_sub_X_ne_zero : (1 - X : k[X]) ≠ 0 := by
  intro h
  simpa using congrArg (eval (0 : k)) h

theorem rootMultiplicity_one_sub_X : (1 - X : k[X]).rootMultiplicity 1 = 1 := by
  have h : (1 - X : k[X]) = (-1) * (X - C 1) := by simp
  rw [h, rootMultiplicity_mul (by rw [← h]; exact one_sub_X_ne_zero), rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero (show ¬ IsRoot (-1 : k[X]) 1 by simp [IsRoot])]

/-- The order of a rational function at a unit is an integer. -/
theorem exists_int_ord (f : RatFunc k) (x : kˣ) : ∃ s : ℤ, ord f x = s :=
  ⟨(f.num.rootMultiplicity (x : k) : ℤ) - f.denom.rootMultiplicity (x : k), by
    simp only [ord, Finsupp.sub_apply, rootsQ_apply]
    push_cast
    rfl⟩

/-- A polynomial factor does not lower the order, unless the product vanishes. -/
theorem ord_poly_mul (P : k[X]) (g : RatFunc k) (x : kˣ) :
    P = 0 ∨ g = 0 ∨ ord (rf P * g) x = (P.rootMultiplicity (x : k) : ℚ) + ord g x := by
  by_cases hP : P = 0
  · exact Or.inl hP
  by_cases hg : g = 0
  · exact Or.inr (Or.inl hg)
  refine Or.inr (Or.inr ?_)
  have p : rf P ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr hP
  rw [ord_mul _ _ p hg, ordRF]

/-- `c z/(1-z)` with `c ≠ 0` has a simple pole at `1`. -/
theorem ord_input {c : k} (hc : c ≠ 0) : ord (rf (C c * X) / rf (1 - X)) 1 = -1 := by
  have h1 : (C c * X : k[X]) ≠ 0 := mul_ne_zero (by simpa using hc) X_ne_zero
  have h2 : ¬ (C c * X : k[X]).IsRoot ((1 : kˣ) : k) := by simp [IsRoot, hc]
  have h := ord_frac (C c * X) (1 - X) h1 one_sub_X_ne_zero (1 : kˣ)
  rw [rootMultiplicity_eq_zero h2, Units.val_one, rootMultiplicity_one_sub_X] at h
  simpa [rf, embed] using h

/-- **The pole argument at `1`** of the printed proof of (R3). If `ℓ ≥ 2`, `q ≠ 0` in `k` and
`B(1) ≠ 0`, then `f(z) - A(z) f(z^q) - B(z) f(z^q)^ℓ` is not a nonzero multiple of `z/(1-z)`: it is regular
at `1` if `f` is, and otherwise its pole order there is `ℓ s ≥ 2`, where `s` is that of `f`. -/
theorem pole_argument (hq : 0 < q) (hqk : (q : k) ≠ 0) (hℓ : 2 ≤ ℓ) (A B : k[X]) (hB : B.eval 1 ≠ 0)
    {c : k} (hc : c ≠ 0) (f : RatFunc k) :
    f - rf A * sig q f - rf B * (sig q f) ^ ℓ ≠ rf (C c * X) / rf (1 - X) := by
  intro e
  have hG := ord_input hc
  rw [← e] at hG
  have hf : f ≠ 0 := by
    rintro rfl
    have h0 : sig q (0 : RatFunc k) = 0 := by rw [sigEq hq, map_zero]
    rw [h0, mul_zero, zero_pow (by omega), mul_zero, sub_zero, sub_zero, ordZero] at hG
    norm_num at hG
  have hs : sig q f ≠ 0 := by
    rw [sigEq hq]
    exact (map_ne_zero_iff _ (II174.sub k hq).injective).mpr hf
  have oS : ord (sig q f) 1 = ord f 1 := by rw [ordSig hq hqk, one_pow]
  have oP : ord ((sig q f) ^ ℓ) 1 = (ℓ : ℚ) * ord f 1 := by rw [ord_pow _ hs, oS]
  have hBr : B.rootMultiplicity (((1 : kˣ) : k)) = 0 :=
    rootMultiplicity_eq_zero (by simpa [IsRoot] using hB)
  have hB0 : B ≠ 0 := by
    rintro rfl
    simp at hB
  have oB : ord (rf B * (sig q f) ^ ℓ) 1 = (ℓ : ℚ) * ord f 1 := by
    rcases ord_poly_mul B ((sig q f) ^ ℓ) 1 with h | h | h
    · exact absurd h hB0
    · exact absurd h (pow_ne_zero _ hs)
    · rw [h, hBr, oP, Nat.cast_zero, zero_add]
  have hℓ' : (2 : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨s, hsZ⟩ := exists_int_ord f (1 : kˣ)
  by_cases reg : 0 ≤ ord f 1
  · -- `f` is regular at `1`
    have oA : 0 ≤ ord (rf A * sig q f) 1 := by
      rcases ord_poly_mul A (sig q f) 1 with h | h | h
      · rw [h, show rf (0 : k[X]) = 0 from map_zero _, zero_mul, ordZero]
      · exact absurd h hs
      · rw [h, oS]
        positivity
    have h := regSub (regSub reg oA) (show 0 ≤ ord (rf B * (sig q f) ^ ℓ) 1 by rw [oB]; positivity)
    rw [hG] at h
    norm_num at h
  · -- `f` has a pole at `1`
    push Not at reg
    have lt : ord (rf B * (sig q f) ^ ℓ) 1 < ord f 1 := by rw [oB]; nlinarith
    have oA : ord f 1 ≤ ord (rf A * sig q f) 1 := by
      rcases ord_poly_mul A (sig q f) 1 with h | h | h
      · rw [h, show rf (0 : k[X]) = 0 from map_zero _, zero_mul, ordZero]
        exact reg.le
      · exact absurd h hs
      · rw [h, oS]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have oU : ord f 1 ≤ ord (f - rf A * sig q f) 1 := by
      by_cases hz : f - rf A * sig q f = 0
      · rw [hz, ordZero]
        exact reg.le
      · rw [sub_eq_add_neg] at hz ⊢
        refine le_trans (le_min le_rfl ?_) (sumLe hz)
        rwa [ordNeg]
    have total : ord (f - rf A * sig q f - rf B * (sig q f) ^ ℓ) 1 = (ℓ : ℚ) * ord f 1 := by
      rw [sub_eq_add_neg _ (rf B * _), add_comm, domAdd, ordNeg, oB]
      · rw [ordNeg]
        exact lt.trans reg
      · rw [ordNeg]
        exact lt.trans_le oU
    rw [hG, hsZ] at total
    have h : (-1 : ℤ) = ℓ * s := by exact_mod_cast total
    have hd : (ℓ : ℤ) ∣ 1 := ⟨-s, by linarith⟩
    have := Int.le_of_dvd one_pos hd
    omega

end Pole

section Tests
variable {q ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ] [IsAlgClosed k]

/-- **(R1), (R2) and (R3) for one equation with input `z/(1-z)`, `Ā = 1 - z`, `B̄(1) ≠ 0` and `D̄ = 1`**, for
any extra letters. -/
theorem tests_simple_point (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q Unit (fun _ => Unit))
    (hA : red k (t.A ()) = 1 - X) (hB : (red k (t.B ())).eval 1 ≠ 0) (hD : red k (t.D ()) = 1)
    (hp : red k (t.p () ()) = X) (ha : t.a () () = 1) (hb : t.b () () = 1) : tests k t := by
  have hℓ : ℓ.Prime := Fact.out
  have hqk : (q : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k ℓ]
    exact hℓ.coprime_iff_not_dvd.mp hqℓ.symm
  have hB0 : red k (t.B ()) ≠ 0 := by
    intro h
    simp [h] at hB
  obtain ⟨H1', H2'⟩ := II177.univ12 (l := ℓ) k hq
  have r1 := h1 t (show H1 ℓ q (fun i => red k (t.A i)) by simpa only [hA] using H1')
  refine ⟨fun i => ?_, r1.1, r1.2, fun i => ?_⟩
  · rw [show i = () from rfl, hA, hD, mul_one]
    exact mul_ne_zero one_sub_X_ne_zero hB0
  · have r2 := h2 hq hqℓ (1 - X : k[X]) (red k (t.B ())) 1 one_sub_X_ne_zero one_ne_zero H2'
    rw [show i = () from rfl, hA, hD]
    refine ⟨r2.1, r2.2, ?_⟩
    rintro s r ⟨g, hg, hr⟩ ⟨f, -, -, e⟩
    refine pole_argument (by omega) hqk hℓ.two_le (1 - X) (red k (t.B ())) hB hr f (e.trans ?_)
    rw [Finset.sum_eq_single_of_mem g hg (fun j _ hj => absurd (Subsingleton.elim j g) hj)]
    rw [show g = () from rfl, hp, ha, hb, pow_one, pow_one]

end Tests

end CandidateII.Zeros
