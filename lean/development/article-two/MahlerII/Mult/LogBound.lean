/-
Theorem A.1, last two sentences (mult.tex 52–59): the bound is polynomial after taking
logarithms, uniformly in the dimension, with an explicit absolute constant (here 42).
This is exactly the form required by Corollary 3.8 `norm:return` (norm.tex 781–790).
-/
import MahlerII.Mult.Descent
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MahlerII.Mult

/-- `Λ = D q Δⁿ (2n)^{n²}`, so `log Λ = log D + log q + n log Δ + n² log(2n)`. -/
def Lam (n q Δ D : ℕ) : ℕ := D * q * Δ ^ n * (2 * n) ^ (n ^ 2)

lemma two_fact_le {n : ℕ} (hn : 1 ≤ n) : 2 * n.factorial ≤ (2 * n) ^ n := by
  rw [mul_pow]
  exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn)
    (Nat.factorial_le_pow n)

lemma Kst_le {n : ℕ} (hn : 1 ≤ n) : Kst n ≤ (2 * n) ^ (7 * n ^ 2) := by
  unfold Kst cst
  have h8 : 8 * n ^ 2 ≤ (2 * n) ^ 3 := by
    have : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 8 * n ^ 2 ≤ 8 * n ^ 3 := by omega
      _ = (2 * n) ^ 3 := by ring
  have h2n : 1 ≤ 2 * n := by omega
  calc 2 * n.factorial * (8 * n ^ 2) ^ (n * (n + 1))
      ≤ (2 * n) ^ n * ((2 * n) ^ 3) ^ (n * (n + 1)) := by
        gcongr
        exact two_fact_le hn
    _ = (2 * n) ^ (n + 3 * (n * (n + 1))) := by rw [← pow_mul, ← pow_add]
    _ ≤ (2 * n) ^ (7 * n ^ 2) := Nat.pow_le_pow_right h2n (by nlinarith)

/-- `C₀ ≤ Λ^19`. -/
lemma C0_le_Lam {n q Δ D : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hΔ : 1 ≤ Δ) (hD : 1 ≤ D) :
    C0c n q Δ D ≤ Lam n q Δ D ^ 19 := by
  have h2n : 1 ≤ 2 * n := by omega
  have e1 : 1 ≤ Δ ^ n := Nat.one_le_pow _ _ hΔ
  have e2 : 1 ≤ (2 * n) ^ (n ^ 2) := Nat.one_le_pow _ _ h2n
  set Λ := Lam n q Δ D with hΛ
  have hDl : D ≤ Λ := by
    rw [hΛ, Lam]; calc D = D * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hql : q ≤ Λ := by
    rw [hΛ, Lam]; calc q = 1 * q * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hΔl : Δ ^ n ≤ Λ := by
    rw [hΛ, Lam]; calc Δ ^ n = 1 * 1 * Δ ^ n * 1 := by ring
      _ ≤ _ := by gcongr
  have h2l : (2 * n) ^ (n ^ 2) ≤ Λ := by
    rw [hΛ, Lam]; calc (2 * n) ^ (n ^ 2) = 1 * 1 * 1 * (2 * n) ^ (n ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hK : Kst n ≤ Λ ^ 7 := by
    calc Kst n ≤ (2 * n) ^ (7 * n ^ 2) := Kst_le hn
      _ = ((2 * n) ^ (n ^ 2)) ^ 7 := by rw [← pow_mul]; ring_nf
      _ ≤ Λ ^ 7 := Nat.pow_le_pow_left h2l 7
  unfold C0c Lc
  calc D * (q * Δ ^ n) ^ 2 * Kst n ^ 2 ≤ Λ * (Λ * Λ) ^ 2 * (Λ ^ 7) ^ 2 := by gcongr
    _ = Λ ^ 19 := by ring

/-- Arithmetic core: the explicit bound of Theorem A.1 implies `ν + 2 ≤ Λ^{42 n⁴}`. -/
lemma poly_of_explicit (n q Δ D ν : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hD : 2 ≤ D)
    (hb : ν ≤ D * (n * C0c n q Δ D ^ (n ^ 2)) ^ (2 * n ^ 2)) :
    ν + 2 ≤ Lam n q Δ D ^ (42 * n ^ 4) := by
  set Λ := Lam n q Δ D with hΛ
  have hΛ2 : 2 ≤ Λ := by
    have e1 : 1 ≤ Δ ^ n := Nat.one_le_pow _ _ (by omega)
    have e2 : 1 ≤ (2 * n) ^ (n ^ 2) := Nat.one_le_pow _ _ (by omega)
    rw [hΛ, Lam]; calc 2 ≤ D * 1 * 1 * 1 := by omega
      _ ≤ _ := by gcongr <;> omega
  have hDl : D ≤ Λ := by
    have e1 : 1 ≤ Δ ^ n := Nat.one_le_pow _ _ (by omega)
    have e2 : 1 ≤ (2 * n) ^ (n ^ 2) := Nat.one_le_pow _ _ (by omega)
    rw [hΛ, Lam]; calc D = D * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr; omega
  have hnl : n ≤ Λ := by
    have e1 : 1 ≤ Δ ^ n := Nat.one_le_pow _ _ (by omega)
    calc n ≤ 2 * n := by omega
      _ ≤ (2 * n) ^ (n ^ 2) := Nat.le_self_pow (by positivity) _
      _ = 1 * 1 * 1 * (2 * n) ^ (n ^ 2) := by ring
      _ ≤ Λ := by rw [hΛ, Lam]; gcongr <;> omega
  have hC := C0_le_Lam hn (by omega : 1 ≤ q) (by omega : 1 ≤ Δ) (by omega : 1 ≤ D)
  have hX : D * (n * C0c n q Δ D ^ (n ^ 2)) ^ (2 * n ^ 2)
      ≤ Λ ^ (1 + (1 + 19 * n ^ 2) * (2 * n ^ 2)) := by
    calc D * (n * C0c n q Δ D ^ (n ^ 2)) ^ (2 * n ^ 2)
        ≤ Λ * (Λ * (Λ ^ 19) ^ (n ^ 2)) ^ (2 * n ^ 2) := by gcongr
      _ = Λ ^ (1 + (1 + 19 * n ^ 2) * (2 * n ^ 2)) := by
          rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_succ']; ring_nf
  calc ν + 2 ≤ D * (n * C0c n q Δ D ^ (n ^ 2)) ^ (2 * n ^ 2) + 2 := by omega
    _ ≤ Λ ^ (1 + (1 + 19 * n ^ 2) * (2 * n ^ 2)) * Λ := by
        have hC1 : 1 ≤ C0c n q Δ D := by
          unfold C0c
          have := Nat.one_le_pow 2 _ (Kst_pos n hn)
          have : 1 ≤ Lc n q Δ ^ 2 := Nat.one_le_pow _ _ (by
            unfold Lc; have := Nat.one_le_pow n Δ (by omega); nlinarith)
          have : 1 ≤ D := by omega
          calc 1 = 1 * 1 * 1 := by ring
            _ ≤ _ := by gcongr
        have hP : 1 ≤ (n * C0c n q Δ D ^ (n ^ 2)) ^ (2 * n ^ 2) :=
          Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        have hX2 : 2 ≤ D * (n * C0c n q Δ D ^ (n ^ 2)) ^ (2 * n ^ 2) := by nlinarith
        set X := D * (n * C0c n q Δ D ^ (n ^ 2)) ^ (2 * n ^ 2)
        set Y := Λ ^ (1 + (1 + 19 * n ^ 2) * (2 * n ^ 2))
        calc X + 2 ≤ Y + Y := by omega
          _ = Y * 2 := by ring
          _ ≤ Y * Λ := Nat.mul_le_mul_left _ hΛ2
    _ = Λ ^ (2 + 2 * n ^ 2 + 38 * n ^ 4) := by rw [← pow_succ]; ring_nf
    _ ≤ Λ ^ (42 * n ^ 4) := Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.one_le_pow 2 n hn])

/-- **Theorem A.1, polynomial form after logarithms** (natural-number version), modulo
`DescentData`: `2 + ord ≤ Λ^{42 n⁴}`. -/
theorem thmA1_poly (t q Δ D : ℕ) (ht : 1 ≤ t) (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hD : 2 ≤ D)
    (S : Assumptions.DescentData (t + 1) D (Lc (t + 1) q Δ) (Kst (t + 1)) (C0c (t + 1) q Δ D)) :
    S.nuP + 2 ≤ Lam (t + 1) q Δ D ^ (42 * (t + 1) ^ 4) :=
  poly_of_explicit (t + 1) q Δ D S.nuP (by omega) hq hΔ hD (thmA1_explicit t q Δ D ht hq hΔ hD S)

/-- **Theorem A.1, uniform logarithmic bound** (mult.tex 53–57), modulo `DescentData`:
`log(2 + ord) ≤ 42 n⁴ (log D + log q + n log Δ + n² log(2n))`, `n = t+1`. -/
theorem thmA1_log (t q Δ D : ℕ) (ht : 1 ≤ t) (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hD : 2 ≤ D)
    (S : Assumptions.DescentData (t + 1) D (Lc (t + 1) q Δ) (Kst (t + 1)) (C0c (t + 1) q Δ D)) :
    Real.log (2 + S.nuP) ≤ 42 * ((t + 1 : ℕ) : ℝ) ^ 4 *
      (Real.log D + Real.log q + ((t + 1 : ℕ) : ℝ) * Real.log Δ
        + ((t + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((t + 1 : ℕ) : ℝ))) := by
  have h := thmA1_poly t q Δ D ht hq hΔ hD S
  have h' : (2 + S.nuP : ℝ) ≤ ((Lam (t + 1) q Δ D : ℕ) : ℝ) ^ (42 * (t + 1) ^ 4) := by
    exact_mod_cast (by omega : 2 + S.nuP ≤ Lam (t + 1) q Δ D ^ (42 * (t + 1) ^ 4))
  have hpos : (0 : ℝ) < 2 + S.nuP := by positivity
  calc Real.log (2 + S.nuP) ≤ Real.log (((Lam (t + 1) q Δ D : ℕ) : ℝ) ^ (42 * (t + 1) ^ 4)) :=
        Real.log_le_log hpos h'
    _ = (42 * (t + 1) ^ 4 : ℕ) * Real.log ((Lam (t + 1) q Δ D : ℕ) : ℝ) := Real.log_pow _ _
    _ = _ := by
        have hD0 : (D : ℝ) ≠ 0 := by positivity
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
        have h20 : (2 * ((t + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        simp only [Lam]
        push_cast
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_pow]
        push_cast; ring

end MahlerII.Mult
