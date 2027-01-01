import CandidateII.Zeros.Opening
import CandidateII.Zeros.Setting

/-!
# The equation of page 2 in the setting of Section 6 (Article II)

* `openingEquation`: `F = z/(1-z) + A(z) F(z^q) + B(z) F(z^{qℓ})` as an `Equation`, with `𝒜 = {1, ℓ}`.
* `openingEquation_deep`: deep independence for all orders under the hypotheses of page 2.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II177 II195 II222 II228 Finset

section OpeningEquation
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {q ℓ : ℕ} [Fact ℓ.Prime]

/-- The equation of page 2 as an equation of Section 6, with `𝒜 = {1, ℓ}`. -/
def openingEquation (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) {A B : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0)
    {f : PowerSeries K} (hf : scalar q ℓ 1 hq A B f) : Equation K q 1 ℓ where
  a :=
    { S := {1, ℓ}
      A := fun d => if d = 1 then A else B
      pq := by omega
      pm := one_pos
      lo := by simp
      hi := by simp
      bounds := by
        intro d hd
        have h1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact ⟨le_rfl, h1⟩
        · rw [Finset.mem_singleton] at hd
          subst hd
          exact ⟨h1, le_rfl⟩
      cop := by
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Nat.coprime_one_left _
        · rw [Finset.mem_singleton] at hd
          subst hd
          exact hqℓ.symm }
  two_le := hq
  lt := (Fact.out : ℓ.Prime).one_lt
  lo_ne := by simpa using hA
  hi_ne := by simpa [(Fact.out : ℓ.Prime).ne_one] using hB
  P := (Polynomial.X, 1 - Polynomial.X)
  f := f
  b := PowerSeries.X * ((1 - PowerSeries.X) ^ 1)⁻¹
  eq := by
    have h1 : (1 : ℕ) ≠ ℓ := (Fact.out : ℓ.Prime).ne_one.symm
    have h2 : q ≠ 0 := by omega
    have h3 : q * ℓ ≠ 0 := Nat.mul_ne_zero (by omega) (Fact.out : ℓ.Prime).ne_zero
    refine hf.2.trans (congrArg _ ?_)
    rw [Finset.sum_pair h1]
    simp only [II230.sub, mul_one, dite_eq_left h2, dite_eq_left h3, ite_true, h1.symm, ite_false]
  rat := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, pow_one, mul_assoc,
      PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  reg := by
    intro z hz h
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_eq_zero] at h
    rw [← h, map_one, norm_one] at hz
    exact lt_irrefl _ hz

/-- Deep independence for all orders for the equation of page 2.

Uses: OpenAI library (through Theorem A.1). -/
theorem openingEquation_deep [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0) {f : PowerSeries K} (hf : scalar q ℓ 1 hq (liftP K A) (liftP K B) f)
    (nA : liftP K A ≠ 0) (nB : liftP K B ≠ 0) : DeepJets (openingEquation hq hqℓ nA nB hf) := by
  intro x hx
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) ℓ
  obtain ⟨G, hG, e⟩ := exists_germ hq hA hB hf
  have h := deep_independence hq hqℓ _ (openingData_tests hq hqℓ hA hB (by simp [ExtraOk]) redA redB) j ()
    (1, 0) (node_permitted j) () hG x hx
  rwa [e] at h

end OpeningEquation

end CandidateII.Zeros
