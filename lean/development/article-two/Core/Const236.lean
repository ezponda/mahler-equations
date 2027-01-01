import Core.Split235
noncomputable section
namespace II236
open II150 II159 II119
variable {K L C Ω E : Type} [Field K] [CharZero K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L] (j : K →+* L)
    [Field C] [Algebra (ZMod l) C] [Field Ω] [Field E] (w : World C Ω E)
def F := (WittVector.map w.ps).comp (redLift l j C)
theorem const (a : base l j) :
    ∃ z : WittVector l Ω, F j w (PowerSeries.C a) = WittVector.map w.inc z := by
  let v := redLift l j C (PowerSeries.C a)
  have fixed (k : ℕ) (n : ℕ) :
      PowerSeries.expand (n+1) (Nat.succ_ne_zero _) (v.coeff k) = v.coeff k := by
    have H := redExpand l j C (n+1) (Nat.succ_ne_zero _) (PowerSeries.C a)
    rw [PowerSeries.expand_C] at H
    exact congrArg (fun y => WittVector.coeff y k) H.symm
  have eq (k : ℕ) : v.coeff k = PowerSeries.C (PowerSeries.constantCoeff (v.coeff k)) := by
    ext n
    by_cases h : n = 0
    · simp [h]
    rw [PowerSeries.coeff_C,if_neg h]
    conv_lhs => rw [← fixed k n]
    exact PowerSeries.coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero h) (Nat.lt_succ_self _))
  refine ⟨WittVector.mk l (fun k => w.c (PowerSeries.constantCoeff (v.coeff k))),?_⟩
  ext k
  change w.ps (v.coeff k) = w.inc (w.c _)
  exact (congrArg w.ps (eq k)).trans (w.atC _)
open II234 II232 MvPolynomial
variable {I : Type} [Fintype I]
theorem lower (P Q : I → Polynomial (base l j)) (D B : Polynomial (base l j))
    (p : ∀ i, (P i).Monic) (q : ∀ i, (Q i).Monic) (d : D.Monic) (e : B.Monic)
    (pd : ∀ i, P i ∣ D) (qe : ∀ i, Q i ∣ B)
    (n m : I → ℕ) (len : ∀ i, n i ≤ m i) (u : I → ℕ → Polynomial (Polynomial (base l j)))
    (ai : Function.Injective (eval₂Hom w.inc (read (fun b : I × Box D B => m b.1)
      (fun b => F j w (column D B (u b.1) b.2))))) :
    Function.Injective (eval₂Hom w.inc (read (fun b : Σ i, Box (P i) (Q i) => n b.1)
      (fun b => F j w (column (P b.1) (Q b.1) (u b.1) b.2)))) := by
  letI := w.inc.toAlgebra
  have H : AlgebraicIndependent Ω (read (fun b : I × Box D B => m b.1)
      (fun b => F j w (column D B (u b.1) b.2))) := ai
  exact II235.blocks P Q D B p q d e pd qe (F j w) (const j w) n m len u H
end II236
