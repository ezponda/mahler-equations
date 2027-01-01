import ArticleOne.I4DescensoNodes
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {J D budget : ℕ} {ρ δ m η : ℝ}

theorem ceiling (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) :
    ∀ᶠ Q : ℕ in atTop, ∀ M : Mesh S J Q δ ρ m, ∀ n : ℕ,
    coeff n (M.filterSide cat true) ≠ 0 → (n:ℝ) < (Q:ℝ)^ρ*Q := by
  let B := (∏ p ∈ S, p^(boxes S J+1))*(budget+1)
  obtain ⟨ep,em,md,_,_,_,_⟩ := h.bounds
  have dp := (ep.trans em).trans md
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (meshBoxes hs h J),
    tendsto_natCast_atTop_atTop.eventually (absorb (show ρ+(1-δ) < ρ+1-δ/2 by linarith)
      ((↑(J^S.card+S.card):ℝ)*B)),eventually_gt_atTop (1:ℕ)] with Q upper small large
  intro M n nz
  have q : (1:ℝ) < Q := by exact_mod_cast large
  have qp : (0:ℝ) < Q := by linarith
  let A := M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = true)
  have sub : A ⊆ M.A := filter_subset _ _
  obtain ⟨y,sum,good⟩ := extract A _ n nz
  have bound (j) (hj : j ∈ A) : (y j:ℝ) ≤ B*((Q:ℝ)^ρ*(Q:ℝ)^(1-δ)) := by
    have hp : 0 < M.H j := by
      exact_mod_cast (show (0:ℝ) < M.H j from lt_of_lt_of_le (by positivity) (M.high j (sub hj)))
    have le : y j ≤ B*M.H j :=
      (Wsupport (good j hj)).2.trans (Nat.mul_le_mul_right _ (cat.good _ hp).2.1)
    have b := (Nat.cast_le (α := ℝ)).mpr le
    rw [Nat.cast_mul] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [M.heights]
    exact (upper M.a (by exact_mod_cast M.eq) j (M.positions ▸ sub hj)).2
  have cap := sum_le_sum bound
  rw [← Nat.cast_sum,sum,sum_const,nsmul_eq_mul] at cap
  have card := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans M.bound)
  rw [rpow_add qp,mul_assoc] at small
  have strict := rpow_lt_rpow_of_exponent_lt q (show ρ+1-δ/2 < ρ+1 by linarith)
  rw [rpow_add qp ρ 1,rpow_one] at strict
  exact (cap.trans ((mul_le_mul_of_nonneg_right card (by positivity)).trans small)).trans_lt strict
end
end I4Descenso
