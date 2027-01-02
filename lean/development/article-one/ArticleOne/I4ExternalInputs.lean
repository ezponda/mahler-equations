import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseArticleR4
import Mathlib.NumberTheory.Height.NumberField
import ArticleOne.I4DescensoEv

/-!
The gap estimate of Section 14, from a lower bound for linear forms in logarithms, which is a hypothesis here.
-/
noncomputable section
namespace I4ExternalInputs
open Real Finset

/-- Bugeaud, Luca, Mignotte and Siksek, JTNB 20 (2008), §8.2, Theorem 3,
real case over ℚ, positive bases. B is the actual maximum. The height is the
logarithmic Weil height in degree one. -/
def MatveevRealQ : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → ℚ), (∀ i, 0 < (x i : ℝ)) →
    ∀ (b : Fin n → ℤ) (A : Fin n → ℝ),
      (∀ i, Height.logHeight₁ (x i) ≤ A i ∧ |log (x i : ℝ)| ≤ A i ∧ 0.16 ≤ A i) →
    ∀ B : ℝ, (∀ i, |(b i : ℝ)| ≤ B) → (∃ i, |(b i : ℝ)| = B) →
    (∏ i, x i ^ b i) ≠ 1 →
    -((1.4 : ℝ) * 30^(n+3) * (n:ℝ)^(4.5:ℝ) * (1 + log B) * ∏ i, A i) <
      log |((∏ i, x i ^ b i : ℚ) : ℝ) - 1|

/-- Rational specialization of the public Matveev.matveev_real signature,
with CReal unfolded. This is a type, not a local proof of the external theorem. -/
def RealStatementAtQ : Prop :=
  ∀ (σ : ℚ →+* ℝ) {n : ℕ}, 0 < n → ∀ (x : Fin n → ℚ), (∀ i, 0 < σ (x i)) →
    ∀ (b : Fin n → ℤ) (A : Fin n → ℝ),
      (∀ i, Height.logHeight₁ (x i) ≤ A i ∧ |log (σ (x i))| ≤ A i ∧ 0.16 ≤ A i) →
    ∀ B : ℝ, (∀ i, |(b i : ℝ)| ≤ B) → (∏ i, x i ^ b i) ≠ 1 →
    let D : ℝ := Module.finrank ℚ ℚ;
    -((1.4 : ℝ) * 30^(n+3) * (n:ℝ)^(4.5:ℝ) * D^2 * (1 + log D) *
      (1 + log B) * ∏ i, A i) < log |σ (∏ i, x i ^ b i) - 1|

theorem realQ_of_statement (m : RealStatementAtQ) : MatveevRealQ := by
  intro n hn x hx b A hA B hB _ nz
  have h := m (Rat.castHom ℝ) hn x hx b A hA B hB nz
  simpa only [Module.finrank_self, Nat.cast_one, one_pow, mul_one, log_one, add_zero,
    Rat.coe_castHom] using h

/-- Convert the published rational-field input to the precise estimate used by
the sparse proof. This includes taking the actual maximum before relaxing it. -/
theorem matveevQ_of_realQ (m : MatveevRealQ) : I4Dispersa.External.MatveevQ := by
  classical
  intro I _ s p b H B hne hH hB data z hz
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let a : Fin s.card → ℕ := fun i => p (e i).val
  let d : Fin s.card → ℤ := fun i => b (e i).val
  have hn := Finset.card_pos.mpr hne
  have ha (i) : 2 ≤ a i := (data _ (e i).property).1
  have hp (i) : 0 < (a i : ℝ) := by
    exact_mod_cast (show 0 < a i from lt_of_lt_of_le (by decide) (ha i))
  have he : ((∏ i, (a i : ℚ) ^ d i : ℚ) : ℝ) = z := by
    push_cast
    calc
      _ = ∏ j : ↥s, (p j.val : ℝ) ^ b j.val :=
        Equiv.prod_comp e (fun j : ↥s => (p j.val : ℝ) ^ b j.val)
      _ = z := Finset.prod_coe_sort s (fun j => (p j : ℝ) ^ b j)
  have hnz : (∏ i, (a i : ℚ) ^ d i) ≠ 1 := by
    intro h
    apply hz
    rw [← he, h]
    norm_num
  have hA (i) : Height.logHeight₁ (a i : ℚ) ≤ H ∧
      |log ((a i : ℚ) : ℝ)| ≤ H ∧ 0.16 ≤ H := by
    have low := ha i
    have : NeZero (a i) := ⟨by omega⟩
    have hi : log (a i : ℝ) ≤ H := (data _ (e i).property).2.1
    rw [Rat.logHeight₁_natCast, Rat.cast_natCast, abs_of_nonneg (Real.log_nonneg
      (show 1 ≤ (a i : ℝ) by exact_mod_cast (show 1 ≤ a i by omega)))]
    exact ⟨hi, hi, by linarith⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |(d i : ℝ)|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < |(d j : ℝ)| := abs_pos.mpr (by
    exact_mod_cast (show d j ≠ 0 from (data _ (e j).property).2.2.1))
  have hmax : |(d j : ℝ)| ≤ B := (data _ (e j).property).2.2.2
  have aux := m hn (fun i => (a i : ℚ)) (fun i => by simpa using hp i)
    d (fun _ => H) hA |(d j : ℝ)| (fun i => hj i (mem_univ i)) ⟨j,rfl⟩ hnz
  rw [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (1.4:ℝ) = 7/5 by norm_num] at aux
  have cn : (1:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast hn
  have mono := Real.log_le_log hpos (hmax.trans
    (show B ≤ (s.card:ℝ)*B by nlinarith))
  have hH' : 0 < H := by linarith
  have hc : 0 ≤ (7/5:ℝ)*30^(s.card+3)*(s.card:ℝ)^(4.5:ℝ)*H^s.card := by positivity
  apply le_trans _ (Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr hz))).le
  apply Real.exp_le_exp.mpr
  rw [mul_right_comm _ (1 + log |(d j:ℝ)|) (H^s.card)] at aux
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
    (show 1 + log |(d j:ℝ)| ≤ 1 + log ((s.card:ℝ)*B) by linarith only [mono]) hc)) aux.le

/-- Conditional only on the indicated external input. -/
theorem openingOfRealQ [ExternalInput.Evertse] (m : I4Base.AllPrimeLogs) : I4Base.OpeningTheorem ∧ I4Base.FunctionalPart :=
  I4Base.articleOfLogs m

end I4ExternalInputs
