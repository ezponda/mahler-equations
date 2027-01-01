import Matveev.Statement

/-!
Run 104. Input (b) of I-R8 (`normal.tex`, "Two arithmetic inputs"), as printed, derived from
the compiled `Matveev.matveev_real` of the port of `lean-matveev-theorem` v0.1.0.

Printed: for distinct primes p₁, …, p_k there is C = C(p₁, …, p_k) such that every nonzero
Λ = ∑ bᵢ log pᵢ with bᵢ ∈ ℤ, |bᵢ| ≤ B and B ≥ 2 satisfies |Λ| ≥ B^(-C).

Here B is any real number ≥ 2. The proof does not use that the primes are distinct.
-/

open Real

namespace InputB104

theorem inputB {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (_hd : Function.Injective p) :
    ∃ C : ℝ, ∀ (b : Fin k → ℤ) (B : ℝ), 2 ≤ B → (∀ i, |(b i : ℝ)| ≤ B) →
      (∑ i, (b i : ℝ) * log (p i)) ≠ 0 →
      B ^ (-C) ≤ |∑ i, (b i : ℝ) * log (p i)| := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun b B _ _ h => absurd (by simp) h⟩
  have l2 : (1 / 2 : ℝ) < log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have two (i : Fin k) : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  have ppos (i : Fin k) : (0 : ℝ) < p i := by linarith [two i]
  have lpos (i : Fin k) : 0 ≤ log (p i : ℝ) := log_nonneg (by linarith [two i])
  -- c₀ = CReal k · ∏ log pᵢ, the constant of `matveev_real` with D = 1 and Aᵢ = log pᵢ.
  set c₀ : ℝ := Matveev.CReal k * ∏ i, log (p i : ℝ) with hc₀
  have c₀pos : 0 ≤ c₀ := by
    refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => lpos i)
    unfold Matveev.CReal; positivity
  refine ⟨3 * c₀ + 2, fun b B hB hbB hΛ => ?_⟩
  set Λ : ℝ := ∑ i, (b i : ℝ) * log (p i) with hΛdef
  -- The product y = ∏ pᵢ^bᵢ in ℝ is exp Λ.
  set y : ℝ := ∏ i, (p i : ℝ) ^ b i with hy
  have ypos : 0 < y := Finset.prod_pos fun i _ => zpow_pos (ppos i) _
  have logy : log y = Λ := by
    rw [hy, Real.log_prod (fun i _ => (zpow_pos (ppos i) _).ne')]
    exact Finset.sum_congr rfl fun i _ => Real.log_zpow _ _
  have yexp : y = exp Λ := by rw [← logy, exp_log ypos]
  -- Hypotheses of `matveev_real` over ℚ with σ the real embedding.
  let σ : ℚ →+* ℝ := Rat.castHom ℝ
  let x : Fin k → ℚ := fun i => (p i : ℚ)
  have hx (i : Fin k) : 0 < σ (x i) := by simpa [σ, x] using ppos i
  have hA (i : Fin k) : Height.logHeight₁ (x i) ≤ log (p i : ℝ) ∧
      |log (σ (x i))| ≤ log (p i : ℝ) ∧ (0.16 : ℝ) ≤ log (p i : ℝ) := by
    have : NeZero (p i) := ⟨(hp i).ne_zero⟩
    refine ⟨by simp [x, Rat.logHeight₁_natCast], by simp [σ, x, abs_of_nonneg (lpos i)], ?_⟩
    have := Real.log_le_log (by norm_num) (two i)
    rw [show (0.16 : ℝ) = 4 / 25 by norm_num]
    linarith
  have σprod : σ (∏ i, x i ^ b i) = y := by
    simp [σ, x, hy, map_prod, map_zpow₀]
  have hne : (∏ i, x i ^ b i) ≠ 1 := by
    intro h1
    apply hΛ
    rw [← logy, ← σprod, h1, map_one, log_one]
  have h := Matveev.matveev_real σ hk x hx b (fun i => log (p i : ℝ)) hA B hbB hne
  simp only [Module.finrank_self, Nat.cast_one, one_pow, mul_one, log_one, add_zero] at h
  rw [σprod, yexp] at h
  -- h : -(CReal k * (1 + log B) * ∏ log pᵢ) < log |exp Λ - 1|
  have key : exp (-(c₀ * (1 + log B))) < |exp Λ - 1| := by
    have hpos : 0 < |exp Λ - 1| := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun he => hΛ ?_)
      rw [← logy, yexp, he, log_one]
    rw [← exp_log hpos]
    refine exp_lt_exp.mpr (lt_of_eq_of_lt ?_ h)
    rw [hc₀]; ring
  have logB : log 2 ≤ log B := log_le_log (by norm_num) hB
  have rp : B ^ (-(3 * c₀ + 2)) = exp (log B * (-(3 * c₀ + 2))) :=
    Real.rpow_def_of_pos (by linarith) _
  rcases le_or_gt |Λ| 1 with small | large
  · have e2 := Real.abs_exp_sub_one_le small
    have gap : 1 ≤ -(c₀ * (1 + log B)) - log B * (-(3 * c₀ + 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ log B by linarith) c₀pos]
    have step : exp (log B * (-(3 * c₀ + 2))) * 2 ≤ exp (-(c₀ * (1 + log B))) := by
      have e1 := add_one_le_exp (-(c₀ * (1 + log B)) - log B * (-(3 * c₀ + 2)))
      calc exp (log B * (-(3 * c₀ + 2))) * 2
          ≤ exp (log B * (-(3 * c₀ + 2))) *
              exp (-(c₀ * (1 + log B)) - log B * (-(3 * c₀ + 2))) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = exp (-(c₀ * (1 + log B))) := by rw [← exp_add]; ring_nf
    rw [rp]
    linarith
  · have : B ^ (-(3 * c₀ + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    linarith

end InputB104
