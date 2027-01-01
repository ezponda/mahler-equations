import WindowLabelMatching

/-! Synchronize the target, ray and offset exclusions with the block
height bound on the same eventual scale. -/
noncomputable section
namespace ArticleI.Manuscript.WindowDegrees
open scoped Classical
open Filter Finset

variable {J M H Y : Type} [Fintype J] [Fintype M] [Fintype H] [Fintype Y]

/-- The arithmetic finiteness input is separated from the concrete
geometric estimates. Once the labelled coefficient equality and its
outside-prime mass are supplied, all three forbidden classes of terms
are excluded on one common tail, including signed offsets. -/
theorem matchGeometricWindow (S : Alphabet) (hs : PrimeSet S) (C η : ℝ)
    (hC : 1 < C) (hη : 0 < η) :
    ∃ Δ > (0:ℝ), ∀ (J M H Y : Type) [Fintype J] [Fintype M] [Fintype H] [Fintype Y]
      (N : ℕ), (∀ n : ℕ, n ≤ N → PrimitiveBandFiniteness S (Fin n)) →
      ∀ (ρ ω γ ε c : ℝ), 0 < γ → 0 < ε → 1 ≤ c →
      ρ+γ+ε < Δ → ω+γ+ε < 1 →
      ∀ᶠ L : ℝ in atTop, ∀ (w : WindowDegrees J M H Y)
        (a : J → S →₀ ℕ) (u : J → ℕ)
        (ray : Y → S →₀ ℕ) (p q : Y → ℕ),
      (∀ j, 0 < u j ∧ (u j : ℝ) ≤ c*L^ρ ∧ w.target j = u j*index S (a j)) →
      (∀ j, L ≤ (index S (a j) : ℝ) ∧ (index S (a j) : ℝ) ≤ C*L) →
      (∀ i j, i ≠ j →
        η ≤ ‖(fun v : S => (a i v : ℝ)/Real.log L) - (fun v : S => (a j v : ℝ)/Real.log L)‖) →
      (∀ y, ray y ≠ 0 ∧ 0 < p y ∧ (p y : ℝ) ≤ c*L^ρ ∧ w.ray y = p y*index S (q y • ray y)) →
      (∀ j y, η ≤ ‖(fun v : S => (a j v : ℝ)/Real.log L) -
        (fun v : S => (ray y v : ℝ)/(∑ s : S, Real.log (s.val : ℝ)*(ray y s : ℝ)))‖) →
      (w.offset.natAbs : ℝ) ≤ L^ω →
      (Fintype.card M ≤ Fintype.card J) →
      (∑ i ∈ w.active, w.signed i = 0) →
      w.active.card ≤ N →
      ((∏ i ∈ w.active, outsideBandMass S (w.signed i).natAbs : ℕ) : ℝ) ≤ L^γ →
      (∀ j (U : Finset H), (∀ a ∈ U, 0 < w.shift a) → w.target j ≠ ∑ a ∈ U, w.shift a) →
      Nonempty w.Match := by
  obtain ⟨Δr,hΔ,rayHeight⟩ := windowScaledRayHeight S hs C η hC hη
  let Δ := min Δr (η*Real.log 2)
  have dp : 0 < Δ := lt_min hΔ (mul_pos hη (Real.log_pos (by norm_num)))
  refine ⟨Δ,dp,?_⟩
  intro J M H Y _ _ _ _ N finiteness ρ ω γ ε c γp εp _ margin offsetMargin
  have ht : ρ+(γ+ε) < η*Real.log 2 := by
    have d := margin.trans_le (min_le_right Δr (η*Real.log 2))
    linarith
  have hr : ρ+(γ+ε) < Δr := by
    have d := margin.trans_le (min_le_left Δr (η*Real.log 2))
    linarith
  have ho : ω+(γ+ε) < 1 := by linarith
  filter_upwards [windowScaledTargetHeight S hs η ρ (γ+ε) c hη ht,
    rayHeight ρ (γ+ε) c hr,windowSizeRatioExclusion 1 1 ω (γ+ε) ho,
    matchFromMinimalSums (J := J) (M := M) (H := H) (Y := Y) S N finiteness γ ε γp εp]
    with L hh rr oo matcher
  intro w a u ray p q wt annuli sep wr away offset degree zero count mass noShift
  have targetPos (j : J) : 0 < w.target j := by
    rw [(wt j).2.2]
    exact Nat.mul_pos (wt j).1 (indexPos hs _)
  apply matcher w targetPos degree zero count mass _ _ _ noShift
  · intro j k ne
    rw [(wt j).2.2,(wt k).2.2]
    apply hh (a j) (a k) (u j) (u k) (wt j).1 (wt k).1 _ (sep j k ne)
    exact max_le (wt j).2.1 (wt k).2.1
  · intro j y _
    rw [(wt j).2.2,(wr y).2.2.2]
    apply rr (a j) (ray y) (wr y).1 (annuli j).1 (annuli j).2 (away j y) (u j) (p y) (q y)
      (wt j).1 (wr y).2.1
    exact max_le (wt j).2.1 (wr y).2.2.1
  · intro j nz
    apply oo (w.target j) w.offset _ nz (by simpa only [one_mul] using offset)
    simp only [Real.rpow_one,Int.natAbs_natCast]
    rw [(wt j).2.2,Nat.cast_mul]
    exact (annuli j).1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast (wt j).1))

end ArticleI.Manuscript.WindowDegrees
