import CandidateII.Joint.LongContact
import CandidateII.Joint.Conclusions

/-!
# Corollary 5.13: the Main Theorem under a longer test for the second parameter

Article II, Corollary 5.13 (`ext:longer-test`): both conclusions of the Main Theorem hold if (R2)(a) is
replaced by the condition that for each index `c` there is `h ≥ 1` for which the system (`ext:chain-test`) has
no solution `u_0, …, u_h` in `C(X)`.

* `independence_complex`, `independence_finite`: independence at the points `α^(q^H)` that satisfy (1.3). The
  passage to both conclusions is `CandidateII.Joint.conclusions_of_independence`.
* `corollary_5_13_complex`, `corollary_5_13_finite`: the corollary for the values in `ℂ`, and at a finite place
  as in Remark 4.5.
* `corollary_5_13_contact`: the contact bound of Corollary 3.12 under the same hypotheses.

Uses the commutative algebra of OpenAI's library through Theorem A.1. No other external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Long
open II105 II106
open scoped Classical Matrix

section Active
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}

/-- Both weights are nonzero at the chosen nodes: `II108.activeOfTests` uses no more than `Ā, B̄ ≠ 0`. -/
theorem active_of_nonzero {C L : Type} [Field C] [CharP C l] [NormedField L] [NormedAlgebra ℚ_[l] L]
    (j : K →+* L) (h : NonzeroWeights C t) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) :
    II108.active t N := by
  intro b d hd
  obtain ⟨hv, hw⟩ := nodes b.1 b.2.val b.2.property
  have hn := h b.1
  rcases hd with h1 | h1 <;> subst d
  · intro h0
    have e : liftP K (t.A b.1) + Polynomial.C b.2.val.2 * liftP K (t.D b.1) = 0 := by
      simpa only [weight, ite_true] using h0
    have ha : red C (t.A b.1) = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      have en := congrArg (fun p : Polynomial K => p.coeff n) e
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, liftP, Polynomial.coeff_map,
        Polynomial.coeff_zero] at en
      have nd : ‖j (algebraMap ℚ K ((t.D b.1).coeff n))‖ ≤ 1 := by
        rw [II108.ratNorm (l := l)]
        exact Padic.norm_rat_le_one (fun h => ((Fact.out : l.Prime).dvd_iff_not_coprime.mp h)
          ((t.ok b.1).2.2.1 n).symm)
      have na : ‖((t.A b.1).coeff n : ℚ_[l])‖ < 1 := by
        rw [← II108.ratNorm j, eq_neg_of_add_eq_zero_left en, map_neg, map_mul, norm_neg, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) nd).trans_lt hw
      rw [Rat.cast_def, norm_div, Padic.norm_natCast_eq_one_iff.mpr ((t.ok b.1).1 n).symm,
        div_one] at na
      rw [(CharP.intCast_eq_zero_iff C l _).mpr (Padic.norm_intCast_lt_one_iff.mp na),
        zero_div, map_zero]
    exact hn (by rw [ha, zero_mul])
  · have ne := (Fact.out : l.Prime).ne_one
    have v : b.2.val.1 ≠ 0 := by
      intro e
      rw [e, map_zero, norm_zero] at hv
      exact zero_ne_one hv
    have B : t.B b.1 ≠ 0 := by
      intro e
      simp [e, red] at hn
    change weight t b.1 b.2.val l ≠ 0
    simp [weight, ne, v, liftP, Polynomial.map_eq_zero, B]

end Active

section Main
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
variable {q ℓ : ℕ} [hp : Fact ℓ.Prime] {I : Type} {G : I → Type}
variable {C L : Type} [Field C] [CharP C ℓ] [IsAlgClosed C] [Algebra (ZMod ℓ) C]
    [Algebra.IsAlgebraic (ZMod ℓ) C] [NormedField L] [NormedAlgebra ℚ_[ℓ] L] [IsAlgClosure ℚ_[ℓ] L]

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] hp [CharP C ℓ] [IsAlgClosed C] [Algebra (ZMod ℓ) C]
  [Algebra.IsAlgebraic (ZMod ℓ) C] [NormedAlgebra ℚ_[ℓ] L] [IsAlgClosure ℚ_[ℓ] L] in
theorem not_zero_of_nodes {t : Data ℓ q I G} {j : K →+* L} {N : I → Set (K × K)}
    (h : NonzeroWeights C t) (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) :
    (∀ i, t.B i ≠ 0) ∧ ∀ i, ∀ x ∈ N i, x.1 ≠ 0 := by
  refine ⟨fun i e => ?_, fun i x hx e => ?_⟩
  · have h1 := h i
    simp [e, red] at h1
  · have h1 := (permitted i x hx).1
    rw [e, map_zero, norm_zero] at h1
    exact zero_ne_one h1

/-- The contact bound of Corollary 3.12 under the hypotheses of Corollary 5.13.
Uses: OpenAI library. -/
theorem corollary_5_13_contact (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : testsLong C t) (j : K →+* L) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    II108.Cor312 q N F := by
  obtain ⟨w⟩ := II155.setup C hq
  exact contact_long t j N F hq hqℓ residual w permitted eqF

/-- Independence at the points `α^(q^H)` that satisfy (1.3), for the values in `ℂ`.
Uses: OpenAI library. -/
theorem independence_complex [Algebra K ℂ] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : testsLong C t) (j : K →+* L) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1) (H : ℕ) :
    AlgebraicIndependent K (fun u : II107.Good t N α H => II181.valAt N ℂ α F H u.val) := by
  have nonzero := nonzeroWeights_of_tests residual
  have contact := corollary_5_13_contact hq hqℓ t residual j N permitted F eqF
  have build := II108.buildPrinted F (active_of_nonzero j nonzero permitted) hq hqℓ hα0 hα1 eqF
    II109.height contact
  exact II106.bridge (fun k (u : II107.Good t N α H) => II106.valAt N α F k u.val) H q hq
    (fun E _ _ => II113.criterion (II117.short q E)) (build H)

/-- Independence at the points `α^(q^H)` that satisfy (1.3), at a finite place.
Uses: OpenAI library. -/
theorem independence_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : testsLong C t) (j : K →+* L) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1) (H : ℕ) :
    AlgebraicIndependent K (fun u : II107.Good t N α H => II181.valAt N Ω α F H u.val) := by
  have nonzero := nonzeroWeights_of_tests residual
  have contact := corollary_5_13_contact hq hqℓ t residual j N permitted F eqF
  have build := II181.build (p := p) F (active_of_nonzero j nonzero permitted) hq hqℓ hα0 hα1 eqF contact
  exact II181.bridge (fun k (u : II107.Good t N α H) => II181.valAt N Ω α F k u.val) H q hq
    (fun E _ _ => II180.criterion (r := p)) (build H)

/-- Corollary 5.13 for the values in `ℂ`, in the form of `II181.Main`. Uses: OpenAI library. -/
theorem conclusions_complex [Algebra K ℂ] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : testsLong C t) (j : K →+* L) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1) :
    Conclusions t N ℂ α F := by
  obtain ⟨hB, hv⟩ := not_zero_of_nodes (nonzeroWeights_of_tests residual) permitted
  exact conclusions_of_independence t N ℂ hq hqℓ hB hv hα0 hα1 eqF
    (independence_complex hq hqℓ t residual j N permitted F eqF α hα0 hα1)

/-- Corollary 5.13 at a finite place, in the form of `II181.Main`. Uses: OpenAI library. -/
theorem conclusions_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : testsLong C t) (j : K →+* L) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1) :
    Conclusions t N Ω α F := by
  obtain ⟨hB, hv⟩ := not_zero_of_nodes (nonzeroWeights_of_tests residual) permitted
  exact conclusions_of_independence t N Ω hq hqℓ hB hv hα0 hα1 eqF
    (independence_finite (p := p) hq hqℓ t residual j N permitted F eqF α hα0 hα1)

end Main

section Printed
open MvPolynomial (aeval)
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
variable {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}

/-- **Corollary 5.13** (A longer test for the second parameter; label `ext:longer-test`), for the values in `ℂ`.
The hypotheses are those of the Main Theorem, except (R2)(a), which is replaced as in `testsLong`: for each
index `c` there is `h ≥ 1` for which (`ext:chain-test`) has no solution in `C(X)`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` is any algebraic closure of `ℚ` with a map to `ℂ`, as in the restated Main Theorem. A solution is
written as a sequence `u : ℕ → C(X)`, of which only `u_0, …, u_h` occur in the system. The sets of inputs
are not assumed nonempty. -/
theorem corollary_5_13_complex [Algebra K ℂ]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : testsLong (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1) :
    -- independence
    ((∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
        (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0) →
      AlgebraicIndependent K (fun z : Index q G N => II106.valAt N α F 0 z)) ∧
    -- rank at every point
    ∀ (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ),
      (∃ H, ∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) ∧
      ∀ H, (∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) →
        ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
          (∀ a, ∃ k, (e a).val.1 = (z k).val.1) ∧
          (∀ k, let R := II105.advance (row t N α) (i k) (z k) (H - i k)
            b k = R.1 ∧ (∀ a, M k a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
          (∀ k, II106.valAt N α F (i k) (z k) =
            algebraMap K ℂ (b k) + ∑ a, algebraMap K ℂ (M k a) * II106.valAt N α F H (e a)) ∧
          Algebra.trdeg K (IntermediateField.adjoin K
            (Set.range fun k => II106.valAt N α F (i k) (z k))) = M.rank ∧
          RingHom.ker (aeval (R := K) fun k => II106.valAt N α F (i k) (z k)) =
            Ideal.span {p | ∃ lam : Fin m → K, M.transpose *ᵥ lam = 0 ∧
              p = ∑ k, MvPolynomial.C (lam k) * (MvPolynomial.X k - MvPolynomial.C (b k))} :=
  have h := conclusions_complex hq hqℓ t residual j N permitted F eqF α hα0 hα1
  ⟨fun piv => h.1 (fun b i => by simpa only [Nat.zero_add] using piv b i), h.2⟩

/-- **Corollary 5.13 at a finite place**, as in Remark 4.5: the values in a complete ultrametric normed field
extension `Ω` of `ℚ_p`, for any prime `p`.

Uses: OpenAI library (through Theorem A.1).
Difference: the corollary is printed for the values in `ℂ`; Remark 4.5 allows other places for the Main
Theorem, and the proof of the corollary is the same there. -/
theorem corollary_5_13_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : testsLong (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1) :
    ((∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
        (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0) →
      AlgebraicIndependent K (fun z : Index q G N => II181.valAt N Ω α F 0 z)) ∧
    ∀ (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ),
      (∃ H, ∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) ∧
      ∀ H, (∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) →
        ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
          (∀ a, ∃ k, (e a).val.1 = (z k).val.1) ∧
          (∀ k, let R := II105.advance (row t N α) (i k) (z k) (H - i k)
            b k = R.1 ∧ (∀ a, M k a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
          (∀ k, II181.valAt N Ω α F (i k) (z k) =
            algebraMap K Ω (b k) + ∑ a, algebraMap K Ω (M k a) * II181.valAt N Ω α F H (e a)) ∧
          Algebra.trdeg K (IntermediateField.adjoin K
            (Set.range fun k => II181.valAt N Ω α F (i k) (z k))) = M.rank ∧
          RingHom.ker (aeval (R := K) fun k => II181.valAt N Ω α F (i k) (z k)) =
            Ideal.span {f | ∃ lam : Fin m → K, M.transpose *ᵥ lam = 0 ∧
              f = ∑ k, MvPolynomial.C (lam k) * (MvPolynomial.X k - MvPolynomial.C (b k))} :=
  have h := conclusions_finite (p := p) hq hqℓ t residual j N permitted F eqF α hα0 hα1
  ⟨fun piv => h.1 (fun b i => by simpa only [Nat.zero_add] using piv b i), h.2⟩

end Printed
end CandidateII.Joint.Long
