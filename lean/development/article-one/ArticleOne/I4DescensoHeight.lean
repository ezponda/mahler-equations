import ArticleOne.I4DescensoUniformCost
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Mesh Filter Real
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {D X J Q budget d e B C : ℕ} {ρ δ m η : ℝ}

theorem fitSquare (h : Parameters S.card D ρ δ m η) :
    ∀ᶠ Q : ℕ in atTop, ∀ u : ℕ, 0 < u → (u:ℝ) ≤ 2*(Q:ℝ)^ρ →
      2*widthAt η Q ≤ u*Q ∧ u*Q+widthAt η Q ≤ Q^2 := by
  obtain ⟨ep,em,md,_,dr,_,rp⟩ := h.bounds
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (absorb (show ρ < 1 by linarith) 4),
    eventually_ge_atTop (2:ℕ)] with Q bound large
  intro u up high
  have q : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have w : (widthAt η Q:ℝ) ≤ (Q:ℝ)^ρ :=
    (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) η)).trans
      (rpow_le_rpow_of_exponent_le q (by linarith))
  rw [rpow_one] at bound
  have wb : 2*widthAt η Q ≤ Q := by exact_mod_cast (show 2*(widthAt η Q:ℝ) ≤ Q by linarith)
  have ub : 2*u ≤ Q := by exact_mod_cast (show 2*(u:ℝ) ≤ Q by linarith)
  exact ⟨wb.trans (Nat.le_mul_of_pos_left _ up),by rw [sq]; nlinarith⟩

theorem heightBound (P R : MvPolynomial I ℤ) (large : 2 ≤ Q)
    (bound : sizeZ R ≤ sizeZ P*Q^C) :
    heightZ R ≤ heightZ P + C*log Q := by
  have q : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have cap : max 2 (sizeZ R:ℝ) ≤ max 2 (sizeZ P:ℝ)*(Q:ℝ)^C := by
    refine max_le ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ q))) ?_
    have h := (Nat.cast_le (α := ℝ)).mpr bound
    rw [Nat.cast_mul,Nat.cast_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have b := log_le_log (by positivity) cap
  rw [log_mul (by positivity) (by positivity),log_pow] at b
  exact b

def Controlled (P : MvPolynomial I ℤ) (Q C : ℕ) (Z A : PS) :=
  ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ (n+2)^C ∧
    Through n d (sizeZ P*(n+2)^C) Z ∧
    ∃ e : ℕ, 0 < e ∧ e ≤ Q^C*(n+2)^C ∧ Through n e (sizeZ P*Q^C*(n+2)^C) A

structure Cleared (P : MvPolynomial I ℤ) (Q C x w : ℕ) (R : MP I) (Z A : PS) : Prop where
  copy : Copies x w Z A
  fit : 2*w ≤ x ∧ x+w ≤ Q^2
  nonzero : R ≠ 0
  drop : R.totalDegree+1 = P.totalDegree
  clear : ∃ d : ℕ, 0 < d ∧ d ≤ Q^C ∧ Through (Q^2) d (sizeZ P*Q^C) Z ∧
    ∃ R' : MvPolynomial I ℤ, ratPoly R' = (d:ℚ) • R ∧ R' ≠ 0 ∧
      R'.totalDegree+1 = P.totalDegree ∧ heightZ R' ≤ heightZ P + C*log Q
  bounds : Controlled P Q C Z A

theorem Through.weaken {Y : PS} (h : Through X d B Y) (le : B ≤ C) :
    Through X d C Y := fun n hn => (h n hn).weaken le
end
end I4Descenso
