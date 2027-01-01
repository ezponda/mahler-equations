import WindowRayDistance

/-! Margins for actual target blocks, including the signed offset. -/
namespace ArticleI.Manuscript
open Filter Finset

@[simp] theorem bandRatioHeight_neg_left (a b : ℤ) :
    bandRatioHeight (-a) b = bandRatioHeight a b := by simp [bandRatioHeight]

@[simp] theorem bandRatioHeight_neg_right (a b : ℤ) :
    bandRatioHeight a (-b) = bandRatioHeight a b := by simp [bandRatioHeight]

theorem bandRatioHeight_comm (a b : ℤ) :
    bandRatioHeight a b = bandRatioHeight b a := by
  simp only [bandRatioHeight]
  rw [Nat.gcd_comm a.natAbs b.natAbs,max_comm]

/-- A constant times a smaller power is eventually strictly smaller,
with no dependence on the terms of a block. -/
theorem windowPowerMargin (c s t : ℝ) (margin : s < t) :
    ∀ᶠ L : ℝ in atTop, 1 < L ∧ c*L^s < L^t := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr margin)).eventually_gt_atTop c
  filter_upwards [grow,eventually_gt_atTop (1:ℝ)] with L hL large
  have Lp := zero_lt_one.trans large
  refine ⟨large,?_⟩
  have g := mul_lt_mul_of_pos_right hL (Real.rpow_pos_of_pos Lp s)
  rwa [← Real.rpow_add Lp,sub_add_cancel] at g

/-- A nonzero term of bounded absolute size cannot lie in the same
low-height block as a target of larger absolute size. The signs play
no role. Used for the offset and small filter positions. -/
theorem windowSizeRatioExclusion (c α β τ : ℝ) (margin : β+τ < α) :
    ∀ᶠ L : ℝ in atTop, ∀ (x y : ℤ),
      L^α ≤ (x.natAbs : ℝ) → y ≠ 0 → (y.natAbs : ℝ) ≤ c*L^β →
      L^τ < (bandRatioHeight x y : ℝ) := by
  filter_upwards [windowPowerMargin c (β+τ) α margin] with L grow
  intro x y hx ny hy
  have relative : (x.natAbs : ℝ) ≤ (y.natAbs : ℝ)*(bandRatioHeight x y : ℝ) := by
    exact_mod_cast windowHeightOffset x y ny
  by_contra! h
  have p := mul_le_mul hy h (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hy)
  rw [mul_assoc,← Real.rpow_add (zero_lt_one.trans grow.1)] at p
  exact grow.2.not_ge (hx.trans (relative.trans p))

/-- The excluded direction controls all points on the ray, even after
the target and the ray term have acquired seed multipliers. -/
theorem windowScaledRayHeight (S : Alphabet) (hs : PrimeSet S) (C η : ℝ)
    (hC : 1 < C) (hη : 0 < η) :
    ∃ Δ > (0:ℝ), ∀ ρ τ c : ℝ, ρ+τ < Δ →
      ∀ᶠ L : ℝ in atTop, ∀ (a u : S →₀ ℕ), u ≠ 0 →
        L ≤ (index S a : ℝ) → (index S a : ℝ) ≤ C*L →
        η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) -
          (fun p : S => (u p : ℝ)/(∑ q : S, Real.log (q.val : ℝ)*(u q : ℝ)))‖ →
        ∀ (i j k : ℕ), 0 < i → 0 < j → (max i j : ℝ) ≤ c*L^ρ →
          L^τ < (bandRatioHeight (i*index S a : ℕ) (j*index S (k • u) : ℕ) : ℝ) := by
  obtain ⟨Δ,L₀,δp,_,ray⟩ := windowUniformHeightFromRay S hs C η hC hη
  refine ⟨Δ,δp,fun ρ τ c margin => ?_⟩
  filter_upwards [eventually_ge_atTop L₀,windowPowerMargin c (ρ+τ) Δ margin] with L ht grow
  intro a u un lo hi away i j k ip jp mult
  have relative := ray L ht a u un lo hi away k
  have scaled : (bandRatioHeight (index S a) (index S (k • u)) : ℝ) ≤
      (max i j : ℝ)*(bandRatioHeight (i*index S a : ℕ) (j*index S (k • u) : ℕ) : ℝ) := by
    exact_mod_cast windowHeightMultipliers _ _ i j (indexPos hs a) (indexPos hs _) ip jp
  by_contra! h
  have p := mul_le_mul mult h (Nat.cast_nonneg _) ((show (0:ℝ) ≤ max (i:ℝ) (j:ℝ) by positivity).trans mult)
  rw [mul_assoc,← Real.rpow_add (zero_lt_one.trans grow.1)] at p
  exact grow.2.not_ge (relative.trans (scaled.trans p))

end ArticleI.Manuscript
