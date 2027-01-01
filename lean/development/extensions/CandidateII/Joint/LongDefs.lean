import CandidateII.Joint.LongTest
import CandidateII.Bridge.FixedParameter
import Core.Local209
import Core.Printed174

/-!
# The local conditions of Section 2 for the longer test

Article II, Corollary 5.13 (`ext:longer-test`), second paragraph of the proof.

* `LocalChain long t w`: (K1), the logarithmic part of (K2) and (K3) as in `II150.Local21`, with
  `a, b ≠ 0`. The pair of (K2) is replaced by the weaker condition that the system (`ext:chain-test`) has no
  solution in `Ω` for all `h` at once, and this condition and `d ≠ 0` are asked only if `long` holds.
  In the lemmas `long` says that the chains have more than one position.
* `localChain_of_local21`: (K1)-(K3) of the text imply it.
* `KernelLocal t w`: the hypotheses of Lemma 3.10 on the density of the kernels, which `LocalChain` implies.
* `testsLong C t`: the hypotheses of the Main Theorem with (R2)(a) replaced by the longer test.
* `testsLong_of_tests`: the case `h = 1`.
* `localChain_of_tests`: the longer test over `C(X)` gives the condition at every site: a solution in `Ω`
  has all its terms in `C(X)`, by projection and (K1).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Long
open II106 II150 II155

variable {l q : ℕ} {I : Type} {G : I → Type}

/-- (K1), the logarithmic part of (K2) and (K3), with `a, b ≠ 0`; if `long` holds, also `d ≠ 0` and: no
sequence in `Ω` solves the system (`ext:chain-test`) for every `h`. -/
def LocalChain (long : Prop) {C Ω E : Type} [Field C] [Field Ω] [Field E] (t : Data l q I G)
    (w : World C Ω E) : Prop :=
  w.exponent = q ∧ (∀ i m, valid l q m → weightAt w m (t.A i) ≠ 0 ∧
    weightAt w m (t.B i) ≠ 0 ∧ (long → weightAt w m (t.D i) ≠ 0)) ∧
  (∀ i m k n, valid l q m → valid l q n → ∀ f : Ω, f ≠ 0 →
    ∀ γ : C, γ ≠ 0 → ∀ r s : ℕ,
    w.σ f/f = w.c γ * (weightAt w m (t.A i)^r / weightAt w n (t.A k)^s) →
    r = s ∧ (0 < r → (i,m) = (k,n))) ∧
  ∀ i m, valid l q m →
    let a := weightAt w m (t.A i)
    let b := weightAt w m (t.B i)
    let d := weightAt w m (t.D i)
    let δ := (Polynomial.X * (red C (t.A i)).derivative).eval₂ w.c (w.x^m) / a
    (long → ¬ ∃ u : ℕ → Ω, ∀ h, ChainEquations l w.σ a b d h u) ∧
    (∀ n : Fin l, ¬ ∃ f : Ω, (q : Ω)*w.σ f-f = δ + n.val) ∧
    (∀ S : Finset (G i), ∀ r : G i → C, (∃ g ∈ S, r g ≠ 0) →
      ¬ ∃ f : Ω, w.tiny f ∧ f =
        (∑ g ∈ S, w.c (r g) * weightAt w m (t.p i g) /
          (1 - (w.x^m)^(t.a i g))^(t.b i g)) + a*w.σ f + b*(w.σ f)^l)

/-- The hypotheses of Lemma 3.10 (`norm:density`): `a, b ≠ 0`, (K1) only for a site compared with itself, with
`e = 1` and `e' = ℓ^k`, and the logarithmic part of (K2). -/
def KernelLocal {C Ω E : Type} [Field C] [Field Ω] [Field E] (t : Data l q I G) (w : World C Ω E) : Prop :=
  ∀ i m, valid l q m →
    let a := weightAt w m (t.A i)
    let δ := (Polynomial.X * (red C (t.A i)).derivative).eval₂ w.c (w.x^m) / a
    a ≠ 0 ∧ weightAt w m (t.B i) ≠ 0 ∧
    (∀ f : Ω, f ≠ 0 → ∀ γ : C, γ ≠ 0 → ∀ k : ℕ, w.σ f/f = w.c γ * (a^1 / a^(l^k)) → k = 0) ∧
    (∀ n : Fin l, ¬ ∃ f : Ω, (q : Ω)*w.σ f-f = δ + n.val)

/-- `Ā_c, B̄_c ≠ 0`: the part of the hypotheses that finiteness and the lifting lemmas use. -/
def NonzeroWeights (C : Type) [Field C] (t : Data l q I G) : Prop :=
  ∀ i, red C (t.A i) * red C (t.B i) ≠ 0

section Local
variable {C Ω E : Type} [Field C] [Field Ω] [Field E] {t : Data l q I G} {w : World C Ω E}

theorem LocalChain.kernel [hp : Fact l.Prime] {long : Prop} (h : LocalChain long t w) : KernelLocal t w :=
  fun i m hm => ⟨(h.2.1 i m hm).1, (h.2.1 i m hm).2.1, fun f hf γ hγ k e => by
    have h1 : 1 = l ^ k := (h.2.2.1 i m i m hm hm f hf γ hγ 1 (l ^ k) e).1
    by_contra hk
    exact (Nat.one_lt_pow hk hp.out.one_lt).ne h1, (h.2.2.2 i m hm).2.1⟩

theorem LocalChain.weaken {long long' : Prop} (h : LocalChain long t w) (H : long' → long) :
    LocalChain long' t w :=
  ⟨h.1, fun i m hm => ⟨(h.2.1 i m hm).1, (h.2.1 i m hm).2.1, fun a => (h.2.1 i m hm).2.2 (H a)⟩,
    h.2.2.1, fun i m hm => ⟨fun a => (h.2.2.2 i m hm).1 (H a), (h.2.2.2 i m hm).2⟩⟩

/-- The conditions (K1)-(K3) of Proposition 2.1 imply those of the longer test. -/
theorem localChain_of_local21 (long : Prop) (h : Local21 t w) : LocalChain long t w :=
  ⟨h.1, fun i m hm => ⟨(h.2.1 i m hm).1, (h.2.1 i m hm).2.1, fun _ => (h.2.1 i m hm).2.2⟩, h.2.2.1,
    fun i m hm => ⟨fun _ hu => (h.2.2.2 i m hm).1
      (chainEquations_one.mp (hu.imp fun _ H => H 1)), (h.2.2.2 i m hm).2⟩⟩

end Local

namespace II209

theorem reverseTests {long : Prop} {C : Type} [Field C] {q' : ℕ} (t : Data l q' I G) (w : Setup C q)
    (loc : LocalChain long t w.world) (_ : Nat.Coprime q' l) : NonzeroWeights C t := by
  have v : valid l q' 1 := ⟨one_pos, Nat.coprime_one_left _⟩
  have non (P : Polynomial ℚ) (h : weightAt w.world 1 P ≠ 0) : red C P ≠ 0 := by
    intro e
    apply h
    simp [weightAt, e]
  exact fun i => mul_ne_zero (non _ (loc.2.1 i 1 v).1) (non _ (loc.2.1 i 1 v).2.1)

end II209

/-- **The hypotheses of Corollary 5.13**: the standing condition and (R1)-(R3), with (R2)(a) replaced by:
for each index there is `h ≥ 1` for which the system (`ext:chain-test`) has no solution in `C(X)`. -/
def testsLong (C : Type) [Field C] (t : Data l q I G) : Prop :=
  (∀ i, red C (t.A i) * red C (t.B i) * red C (t.D i) ≠ 0) ∧
  (∀ i m, valid l q m → ¬ cob q (divA t i m : Cˣ → ℚ)) ∧
  (∀ i m j n, valid l q m → valid l q n → (i, m) ≠ (j, n) →
    ∀ r : ℚ, 0 < r → ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t j n y)) ∧
  ∀ i, let A := II106.rf (red C (t.A i))
       let B := II106.rf (red C (t.B i))
       let D := II106.rf (red C (t.D i))
       (∃ h : ℕ, 1 ≤ h ∧ ¬ ∃ u : ℕ → RatFunc C, ChainEquations l (sig q) A B D h u) ∧
       (∀ n : Fin l, ¬ ∃ f : RatFunc C, (q : RatFunc C) * sig q f - f =
         II106.rf (Polynomial.X * Polynomial.derivative (red C (t.A i))) / A + (n.val : RatFunc C)) ∧
       (∀ s : Finset (G i), ∀ r : G i → C, (∃ g ∈ s, r g ≠ 0) →
         ¬ ∃ f : RatFunc C, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
          f - A * sig q f - B * (sig q f) ^ l =
          ∑ g ∈ s, II106.rf (Polynomial.C (r g) * red C (t.p i g)) /
            II106.rf ((1 - Polynomial.X ^ (t.a i g)) ^ (t.b i g)))

/-- The case `h = 1` is (R2)(a): the hypotheses of the Main Theorem imply those of Corollary 5.13. -/
theorem testsLong_of_tests {C : Type} [Field C] {t : Data l q I G} (h : tests C t) : testsLong C t :=
  ⟨h.1, h.2.1, h.2.2.1, fun i => ⟨⟨1, le_rfl, fun hu =>
    (h.2.2.2 i).1 (chainEquations_one.mp hu)⟩, (h.2.2.2 i).2⟩⟩

theorem nonzeroWeights_of_tests {C : Type} [Field C] {t : Data l q I G} (h : testsLong C t) :
    NonzeroWeights C t := fun i => left_ne_zero_of_mul (h.1 i)

section Projection
variable [hp : Fact l.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharP C l] {t : Data l q I G}

/-- (K1), the logarithmic part of (K2) and (K3) from the hypotheses without (R2)(a). -/
theorem localChain_false (hq : 2 ≤ q) (cop : Nat.Coprime q l) (h : testsLong C t) (w : Setup C q) :
    LocalChain False t w.world := by
  have h1 := Bridge.localAt_of_tests (S := fun _ => False) hq cop (t := t)
    ⟨fun i => ⟨left_ne_zero_of_mul (h.1 i), fun a => a.elim⟩, h.2.1, h.2.2.1,
      fun i => ⟨fun a => a.elim, (h.2.2.2 i).2⟩⟩ w
  exact ⟨h1.1, h1.2.1, h1.2.2.1, fun i m hm => ⟨fun a => a.elim, (h1.2.2.2 i m hm).2⟩⟩

/-- A solution in `Ω` of the system for every `h` consists of elements of `C(X)`, where `X = x^m`. -/
theorem rational_of_solution (hq : 2 ≤ q) (cop : Nat.Coprime q l) (h : testsLong C t) (w : Setup C q)
    (i : I) {m : ℕ} (hm : valid l q m) {u : ℕ → O C}
    (hu : ∀ h, ChainEquations l w.world.σ (weightAt w.world m (t.A i)) (weightAt w.world m (t.B i))
      (weightAt w.world m (t.D i)) h u) (n : ℕ) :
    ∃ r : RatFunc C, II174.rho w m hm.1 r = u n := by
  have loc := localChain_false hq cop h w
  have q0 : (q : C) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff C l]
    exact fun h => hp.out.ne_one
      (Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h (dvd_refl l) : l ∣ 1))
  have stable := (II174.lemma22 w q0 m hm.1).1
  let A := II106.rf (red C (t.A i))
  let B := II106.rf (red C (t.B i))
  let D := II106.rf (red C (t.D i))
  let ρ := II174.rho w m hm.1
  have ρA : ρ A = weightAt w.world m (t.A i) := II174.rho_weight w m hm.1 (t.A i)
  have ρB : ρ B = weightAt w.world m (t.B i) := II174.rho_weight w m hm.1 (t.B i)
  have ρD : ρ D = weightAt w.world m (t.D i) := II174.rho_weight w m hm.1 (t.D i)
  have a0 := (loc.2.1 i m hm).1
  have hA : A ≠ 0 := by
    intro e
    apply a0
    rw [← ρA, e, map_zero]
  induction n with
  | zero =>
    have h0 := (hu 0).1
    rw [← ρA, ← ρD, ← map_div₀] at h0
    exact II174.difference stable (D / A) (u 0) h0
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    have h1 := (hu (n + 1)).2 n (Nat.lt_succ_self n)
    let N := l ^ (n + 1) - 1
    let V := (B ^ l ^ n * r - B * II106.sig q r ^ l) / A
    have hV : ρ V = (weightAt w.world m (t.B i) ^ l ^ n * u n -
        weightAt w.world m (t.B i) * w.world.σ (u n) ^ l) / weightAt w.world m (t.A i) := by
      have h3 : ρ r = u n := hr
      have h2 : ρ (II106.sig q r) = w.world.σ (u n) := by
        rw [← h3]
        exact (II174.rho_sig w m hm.1 r).symm
      simp only [V, map_div₀, map_sub, map_mul, map_pow, h2, h3, ρA, ρB]
    have H : w.σ (u (n + 1)) = ρ (A ^ N) * u (n + 1) + ρ V := by
      rw [hV, map_pow, ρA]
      exact sub_eq_iff_eq_add'.mp h1
    obtain ⟨s, hs⟩ := II174.affine stable _ _ (pow_ne_zero _ hA) _ H
    refine ⟨s, ?_⟩
    by_contra hne
    have v0 : u (n + 1) - ρ s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have ev : w.world.σ (u (n + 1) - ρ s) = weightAt w.world m (t.A i) ^ N * (u (n + 1) - ρ s) := by
      have h3 : w.σ (ρ s) = ρ (A ^ N) * ρ s + ρ V := by
        rw [← map_mul, ← map_add, ← hs]
        exact II174.rho_sig w m hm.1 s
      change w.σ (u (n + 1) - ρ s) = _
      rw [map_sub, H, h3, map_pow, ρA]
      ring
    have h4 := (loc.2.2.1 i m i m hm hm _ v0 1 one_ne_zero N 0 (by
      rw [ev, map_one, one_mul, pow_zero, div_one, mul_div_cancel_right₀ _ v0])).1
    have h5 : 1 < l ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) hp.out.one_lt
    omega

/-- **The local conditions from the longer test** (Corollary 5.13, second paragraph of the proof). -/
theorem localChain_of_tests (long : Prop) (hq : 2 ≤ q) (cop : Nat.Coprime q l) (h : testsLong C t)
    (w : Setup C q) : LocalChain long t w.world := by
  have loc := localChain_false hq cop h w
  suffices H : ∀ i m, valid l q m → ¬ ∃ u : ℕ → O C, ∀ h, ChainEquations l w.world.σ
      (weightAt w.world m (t.A i)) (weightAt w.world m (t.B i)) (weightAt w.world m (t.D i)) h u by
    refine ⟨loc.1, fun i m hm => ⟨(loc.2.1 i m hm).1, (loc.2.1 i m hm).2.1, fun _ hd => ?_⟩, loc.2.2.1,
      fun i m hm => ⟨fun _ => H i m hm, (loc.2.2.2 i m hm).2⟩⟩
    refine H i m hm ⟨fun _ => 0, fun h => ?_⟩
    rw [hd]
    exact chainEquations_zero hp.out.ne_zero (map_zero _) h
  rintro i m hm ⟨u, hu⟩
  choose r hr using rational_of_solution hq cop h w i hm hu
  obtain ⟨h0, -, no⟩ := (h.2.2.2 i).1
  apply no
  let ρ := II174.rho w m hm.1
  have ρA : ρ (II106.rf (red C (t.A i))) = weightAt w.world m (t.A i) := II174.rho_weight w m hm.1 (t.A i)
  have ρB : ρ (II106.rf (red C (t.B i))) = weightAt w.world m (t.B i) := II174.rho_weight w m hm.1 (t.B i)
  have ρD : ρ (II106.rf (red C (t.D i))) = weightAt w.world m (t.D i) := II174.rho_weight w m hm.1 (t.D i)
  have ρr (n : ℕ) : ρ (r n) = u n := hr n
  have ρσ (n : ℕ) : ρ (II106.sig q (r n)) = w.world.σ (u n) := by
    rw [← ρr n]
    exact (II174.rho_sig w m hm.1 (r n)).symm
  refine ⟨r, ρ.injective ?_, fun n hn => ρ.injective ?_⟩
  · rw [map_sub, map_div₀, ρσ, ρr, ρA, ρD]
    exact (hu h0).1
  · simp only [map_sub, map_div₀, map_mul, map_pow, ρσ, ρr, ρA, ρB]
    exact (hu h0).2 n hn

end Projection
end CandidateII.Joint.Long
