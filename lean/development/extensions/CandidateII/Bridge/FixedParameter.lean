import CandidateII.Bridge.LocNonzero
import Core.Return174

/-!
# The local criterion without the condition on `D̄` at some indices

The paragraph "A fixed second parameter" of Article II omits `D̄_c ≠ 0` and the pair in (R2) at some
indices `c`. `localAt_of_tests` proves its first claim: with `S` the set of the other indices, (K1), (K3)
and the logarithmic part of (K2) hold at every index, and `d ≠ 0` and the pair in (K2) at the indices of
`S`. The conclusions of the Main Theorem under these hypotheses are not proved here.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge
open II106 II150 II155 Polynomial
open scoped Classical

/-- `σu - u = 1` has no rational solution. -/
theorem sig_sub_ne_one {C : Type} [Field C] {q : ℕ} (hq : 2 ≤ q) (u : RatFunc C) :
    sig q u - u ≠ 1 := by
  intro h
  have q0 : 0 < q := by omega
  have rinj : Function.Injective (rf : C[X] → RatFunc C) := IsFractionRing.injective C[X] (RatFunc C)
  have rmul (a b : C[X]) : rf (a * b) = rf a * rf b := map_mul _ a b
  have radd (a b : C[X]) : rf (a + b) = rf a + rf b := map_add _ a b
  have rne {a : C[X]} (ha : a ≠ 0) : rf a ≠ 0 := fun h0 => ha (rinj (h0.trans (map_zero _).symm))
  let N := u.num
  let D := u.denom
  have D0 : D ≠ 0 := u.denom_ne_zero
  have E0 : D.comp (X ^ q) ≠ 0 := by
    rw [← expand_eq_comp_X_pow]
    exact (expand_ne_zero q0).mpr D0
  have hu : u = rf N / rf D := (RatFunc.num_div_denom u).symm
  have eq : N.comp (X ^ q) * D = D.comp (X ^ q) * (N + D) := by
    apply rinj
    have h1 : rf (N.comp (X ^ q)) / rf (D.comp (X ^ q)) - rf N / rf D = 1 := by
      rw [← hu]
      exact h
    have a := rne D0
    have b := rne E0
    field_simp at h1
    rw [rmul, rmul, radd]
    linear_combination h1
  have ev (P : C[X]) : (P.comp (X ^ q)).eval 0 = P.eval 0 := by simp [eval_comp, q0.ne']
  by_cases hD : D.eval 0 = 0
  · have hN : N.eval 0 ≠ 0 := by
      intro hN
      obtain ⟨a, b, hab⟩ := u.isCoprime_num_denom
      have := congrArg (eval 0) hab
      simp only [eval_add, eval_mul, eval_one] at this
      rw [show u.num.eval 0 = 0 from hN, show u.denom.eval 0 = 0 from hD] at this
      simp at this
    let k := D.rootMultiplicity 0
    have kpos : 0 < k := (rootMultiplicity_pos D0).mpr hD
    have hk : X ^ k ∣ D := by simpa using pow_rootMultiplicity_dvd D 0
    have h2 : X ^ (k + 1) ∣ D.comp (X ^ q) := by
      obtain ⟨R, hR⟩ := hk
      have h3 : D.comp (X ^ q) = X ^ (q * k) * R.comp (X ^ q) := by
        conv_lhs => rw [hR]
        rw [mul_comp, pow_comp, X_comp, ← pow_mul]
      rw [h3]
      refine (pow_dvd_pow X ?_).mul_right _
      nlinarith
    have h4 : X ^ (k + 1) ∣ N.comp (X ^ q) * D := by
      rw [eq]
      exact h2.mul_right _
    have cop : IsCoprime (X ^ (k + 1)) (N.comp (X ^ q)) := by
      apply IsCoprime.pow_left
      refine (irreducible_X.coprime_iff_not_dvd).mpr (fun hd => hN ?_)
      rw [← ev N]
      simpa [coeff_zero_eq_eval_zero] using X_dvd_iff.mp hd
    have h5 : (X - Polynomial.C (0 : C)) ^ (k + 1) ∣ D := by
      simpa using cop.dvd_of_dvd_mul_left h4
    have := (le_rootMultiplicity_iff D0).mpr h5
    omega
  · have h1 := congrArg (eval 0) eq
    simp only [eval_mul, eval_add, ev] at h1
    have : D.eval 0 * D.eval 0 = 0 := by linear_combination -h1
    exact hD (mul_self_eq_zero.mp this)

variable {l q : ℕ} {I : Type} {G : I → Type}

/-- The hypotheses `II106.tests`, with `D̄_i ≠ 0` and (R2)(a) only at the indices of `S`. -/
def testsAt (S : I → Prop) (C : Type) [Field C] (t : Data l q I G) : Prop :=
  (∀ i, red C (t.A i) * red C (t.B i) ≠ 0 ∧ (S i → red C (t.D i) ≠ 0)) ∧
  (∀ i m, valid l q m → ¬ cob q (divA t i m : Cˣ → ℚ)) ∧
  (∀ i m j n, valid l q m → valid l q n → (i, m) ≠ (j, n) →
    ∀ r : ℚ, 0 < r → ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t j n y)) ∧
  ∀ i, let A := II106.rf (red C (t.A i))
       let B := II106.rf (red C (t.B i))
       let D := II106.rf (red C (t.D i))
       (S i → ¬ ∃ u v : RatFunc C, sig q u - u = D / A ∧
         sig q v - A ^ (l - 1) * v = B / A * (u - (sig q u) ^ l)) ∧
       LogTest C t i ∧
       (∀ s : Finset (G i), ∀ r : G i → C, (∃ g ∈ s, r g ≠ 0) →
         ¬ ∃ f : RatFunc C, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
          f - A * sig q f - B * (sig q f) ^ l =
          ∑ g ∈ s, II106.rf (Polynomial.C (r g) * red C (t.p i g)) /
            II106.rf ((1 - X ^ (t.a i g)) ^ (t.b i g)))

/-- `II150.Local21`, with `d ≠ 0` and the pair in (K2) only at the indices of `S`. -/
def LocalAt (S : I → Prop) {C Ω E : Type} [Field C] [Field Ω] [Field E] (t : Data l q I G)
    (w : World C Ω E) : Prop :=
  w.exponent = q ∧ (∀ i m, valid l q m → weightAt w m (t.A i) ≠ 0 ∧
    weightAt w m (t.B i) ≠ 0 ∧ (S i → weightAt w m (t.D i) ≠ 0)) ∧
  (∀ i m k n, valid l q m → valid l q n → ∀ f : Ω, f ≠ 0 →
    ∀ γ : C, γ ≠ 0 → ∀ r s : ℕ,
    w.σ f/f = w.c γ * (weightAt w m (t.A i)^r / weightAt w n (t.A k)^s) →
    r = s ∧ (0 < r → (i,m) = (k,n))) ∧
  ∀ i m, valid l q m →
    let a := weightAt w m (t.A i)
    let b := weightAt w m (t.B i)
    let d := weightAt w m (t.D i)
    let δ := (Polynomial.X * (red C (t.A i)).derivative).eval₂ w.c (w.x^m) / a
    (S i → ¬ ∃ u v : Ω, w.σ u-u = d/a ∧ w.σ v-a^(l-1)*v = b/a*(u-(w.σ u)^l)) ∧
    (∀ n : Fin l, ¬ ∃ f : Ω, (q : Ω)*w.σ f-f = δ + n.val) ∧
    (∀ T : Finset (G i), ∀ r : G i → C, (∃ g ∈ T, r g ≠ 0) →
      ¬ ∃ f : Ω, w.tiny f ∧ f =
        (∑ g ∈ T, w.c (r g) * weightAt w m (t.p i g) /
          (1 - (w.x^m)^(t.a i g))^(t.b i g)) + a*w.σ f + b*(w.σ f)^l)

/-- The data with `A i` in the place of `D i` at the indices outside `S`. -/
def swapAt (S : I → Prop) (t : Data l q I G) : Data l q I G :=
  { t with
    D := fun i => if S i then t.D i else t.A i
    ok := fun i => ⟨(t.ok i).1, (t.ok i).2.1, by
      split
      · exact (t.ok i).2.2.1
      · exact (t.ok i).1, (t.ok i).2.2.2⟩ }

theorem swapAt_mem {S : I → Prop} (t : Data l q I G) {i : I} (h : S i) : (swapAt S t).D i = t.D i :=
  ite_eq_left h

theorem swapAt_not_mem {S : I → Prop} (t : Data l q I G) {i : I} (h : ¬ S i) :
    (swapAt S t).D i = t.A i :=
  ite_eq_right h

theorem tests_swapAt {S : I → Prop} {C : Type} [Field C] (hq : 2 ≤ q) {t : Data l q I G}
    (h : testsAt S C t) : tests C (swapAt S t) := by
  have hA (i : I) : red C (t.A i) ≠ 0 := left_ne_zero_of_mul (h.1 i).1
  refine ⟨fun i => mul_ne_zero (h.1 i).1 ?_, h.2.1, h.2.2.1, fun i => ⟨?_, (h.2.2.2 i).2⟩⟩
  · by_cases hi : S i
    · rw [swapAt_mem t hi]
      exact (h.1 i).2 hi
    · rw [swapAt_not_mem t hi]
      exact hA i
  · by_cases hi : S i
    · have := (h.2.2.2 i).1 hi
      rw [swapAt_mem t hi]
      exact this
    · rw [swapAt_not_mem t hi]
      rintro ⟨u, v, hu, -⟩
      refine sig_sub_ne_one hq u (hu.trans (div_self ?_))
      exact fun h0 => hA i
        (IsFractionRing.injective C[X] (RatFunc C) (h0.trans (map_zero _).symm))

/-- Proposition 2.1 without `D̄_i ≠ 0` and (R2)(a) at the indices outside `S`. -/
theorem localAt_of_tests [Fact l.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharP C l]
    {S : I → Prop} (hq : 2 ≤ q) (cop : Nat.Coprime q l) {t : Data l q I G} (h : testsAt S C t)
    (w : Setup C q) : LocalAt S t w.world := by
  have h1 := II174.prop21 (swapAt S t) hq cop (tests_swapAt hq h) w
  refine ⟨h1.1, fun i m hm => ⟨(h1.2.1 i m hm).1, (h1.2.1 i m hm).2.1, fun hi => ?_⟩, h1.2.2.1,
    fun i m hm => ⟨fun hi => ?_, (h1.2.2.2 i m hm).2⟩⟩
  · have := (h1.2.1 i m hm).2.2
    rwa [swapAt_mem t hi] at this
  · have := (h1.2.2.2 i m hm).1
    rw [swapAt_mem t hi] at this
    exact this

end CandidateII.Bridge
