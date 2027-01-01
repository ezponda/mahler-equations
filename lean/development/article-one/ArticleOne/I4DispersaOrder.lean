import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open MvPowerSeries
variable {σ k : Type} [DecidableEq σ] [Field k]
def Bounded (w : (σ →₀ ℕ) → ℝ) (b : ℝ) (F : MvPowerSeries σ k) :=
  ∀ a, b < w a → coeff a F = 0

theorem interval (w : (σ →₀ ℕ) → ℝ) (wa : ∀ a b, w (a+b) = w a + w b)
    (wn : ∀ a, 0 ≤ w a) (D F : MvPowerSeries σ k) (hd : D ≠ 0)
    {B y : ℝ} (hy : 0 ≤ y) (d : Bounded w B D) (n : Bounded w B (D*F))
    (inf : ¬ Bounded w y F) :
    ∃ a, y < w a ∧ w a ≤ y+B ∧ coeff a F ≠ 0 := by
  by_contra! gap
  let G : MvPowerSeries σ k := fun a => if w a ≤ y then coeff a F else 0
  have cg (a) : coeff a G = if w a ≤ y then coeff a F else 0 := rfl
  have eq : D * G = D * F := by
    apply MvPowerSeries.ext
    intro a
    by_cases h : w a ≤ y+B
    · rw [coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← e, wa] at h
      rw [cg]
      split
      · rfl
      · rw [gap p.2 (by linarith) (by linarith [wn p.1])]
    · rw [n a (by linarith), coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← e, wa] at h
      rw [cg]
      split
      · rw [d p.1 (by linarith), zero_mul]
      · rw [mul_zero]
  apply inf
  rw [← mul_left_cancel₀ hd eq]
  intro a ha
  rw [cg, if_neg (not_le.mpr ha)]

variable [Fintype σ]
def weight (p : σ → ℕ) (a : σ →₀ ℕ) : ℝ := ∑ i, (a i : ℝ) * Real.log (p i)

theorem weight_add (p : σ → ℕ) (a b : σ →₀ ℕ) :
    weight p (a+b) = weight p a + weight p b := by
  simp [weight, add_mul, Finset.sum_add_distrib]

theorem weight_nn (p : σ → ℕ) (hp : ∀ i, 1 ≤ p i) (a : σ →₀ ℕ) :
    0 ≤ weight p a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast hp i))

theorem boxBound (p : σ → ℕ) {M : ℝ} (hm : 0 ≤ M) (h : ∀ i, Real.log (p i) ≤ M)
    (D : MvPowerSeries σ k) (b : ℕ) (box : ∀ a, coeff a D ≠ 0 → ∀ i, a i ≤ b) :
    Bounded (weight p) (Fintype.card σ * (b : ℝ) * M) D := by
  intro a ha
  by_contra hn
  apply not_le.mpr ha
  calc
    _ ≤ ∑ _i : σ, (b : ℝ) * M := Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (h i) (by positivity)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast box a hn i) hm)
    _ = _ := by simp [mul_assoc]

def slice (F : MvPowerSeries σ k) (q : ℕ) (r : σ →₀ ℕ) : MvPowerSeries σ k :=
  fun a => coeff (r + q • a) F

theorem many (p : σ → ℕ) (hp : ∀ i, 1 ≤ p i)
    (D F : MvPowerSeries σ k) (q : ℕ) (r : σ →₀ ℕ) (hd : D ≠ 0)
    {B y : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ B)
    (d : Bounded (weight p) B D) (n : Bounded (weight p) B (D * slice F q r))
    (inf : ∀ x, ¬ Bounded (weight p) x (slice F q r)) (J : ℕ) :
    ∃ a : Fin J → (σ →₀ ℕ), Function.Injective a ∧ ∀ i,
      y < weight p (a i) ∧ weight p (a i) ≤ y + J * B ∧ coeff (r + q • a i) F ≠ 0 := by
  choose a ha using fun i : Fin J => interval _ (weight_add p) (weight_nn p hp)
    D _ hd (y := y + i.val * B) (by positivity) d n (inf _)
  have sep (i j : Fin J) (h : i < j) : weight p (a i) < weight p (a j) := by
    have le : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [(ha i).2.1, (ha j).1, mul_le_mul_of_nonneg_right le hb]
  refine ⟨a, fun i j e => (show StrictMono (fun i => weight p (a i)) from
    fun _ _ h => sep _ _ h).injective (congrArg (weight p) e), fun i => ⟨?_, ?_, (ha i).2.2⟩⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (ha i).1
  · have le : (i.val : ℝ) + 1 ≤ J := by exact_mod_cast i.isLt
    linarith [(ha i).2.1, mul_le_mul_of_nonneg_right le hb]
