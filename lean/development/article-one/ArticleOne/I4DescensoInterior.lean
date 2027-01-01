import ArticleOne.I4DescensoAffine
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {J D budget : ℕ} {ρ δ m η : ℝ}

theorem supportBound (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) :
    ∀ᶠ Q : ℕ in atTop, ∀ M : Mesh S J Q δ ρ m, ∀ n : ℕ,
    let A := M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = true)
    (n ≤ ∑ j ∈ A, (cat.P (M.H j)).natDegree*M.H j) → (n:ℝ) < (Q:ℝ)^ρ*Q := by
  let B := (∏ p ∈ S, p^(boxes S J+1))*(budget+1)
  obtain ⟨ep,em,md,_,_,_,_⟩ := h.bounds
  have dp := (ep.trans em).trans md
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (meshBoxes hs h J),
    tendsto_natCast_atTop_atTop.eventually (absorb (show ρ+(1-δ) < ρ+1-δ/2 by linarith)
      ((↑(J^S.card+S.card):ℝ)*B)),eventually_gt_atTop (1:ℕ)] with Q upper small large
  intro M n A nz
  have q : (1:ℝ) < Q := by exact_mod_cast large
  have qp : (0:ℝ) < Q := by linarith
  have sub : A ⊆ M.A := filter_subset _ _
  let y := fun j => (cat.P (M.H j)).natDegree*M.H j
  have bound (j) (hj : j ∈ A) : (y j:ℝ) ≤ B*((Q:ℝ)^ρ*(Q:ℝ)^(1-δ)) := by
    have hp : 0 < M.H j := by
      exact_mod_cast (show (0:ℝ) < M.H j from lt_of_lt_of_le (by positivity) (M.high j (sub hj)))
    have le : y j ≤ B*M.H j :=
      Nat.mul_le_mul_right _ (cat.good _ hp).2.1
    have b := (Nat.cast_le (α := ℝ)).mpr le
    rw [Nat.cast_mul B] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [M.heights]
    exact (upper M.a (by exact_mod_cast M.eq) j (M.positions ▸ sub hj)).2
  have cap := sum_le_sum bound
  rw [← Nat.cast_sum,sum_const,nsmul_eq_mul] at cap
  have card := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans M.bound)
  rw [rpow_add qp,mul_assoc] at small
  have strict := rpow_lt_rpow_of_exponent_lt q (show ρ+1-δ/2 < ρ+1 by linarith)
  rw [rpow_add qp ρ 1,rpow_one] at strict
  exact (((Nat.cast_le.mpr nz).trans cap).trans ((mul_le_mul_of_nonneg_right card (by positivity)).trans small)).trans_lt strict
theorem interior (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) :
    ∀ᶠ Q : ℕ in atTop, ∀ (M : Mesh S J Q δ ρ m) (u : ℕ), (Q:ℝ)^ρ ≤ u →
      ∀ (j : Tag S J), j ∈ M.A → Q ≤ M.H j ^ 2 →
      ∀ (f s k : ℕ) (v : ℕ → ℚ), 0 < s → f*s ∣ M.H j →
      (∀ n, v (n+f) = v n) → k+1 ≤ budget →
      coeff (u*Q) (M.filterSide cat true * periodic s k v) = 0 := by
  filter_upwards [supportBound hs h cat,eventually_gt_atTop (0:ℕ)] with Q bound qp
  intro M u low j hj plus f s k v sp dv per cap
  let A := M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = true)
  have ja : j ∈ A := mem_filter.mpr ⟨hj,by simpa using plus⟩
  let w := fun z => W (cat.P (M.H z)) (M.H z)
  have hp : 0 < M.H j := by
    exact_mod_cast (show (0:ℝ) < M.H j from lt_of_lt_of_le (by positivity) (M.high j hj))
  have clear := (cat.good _ hp).2.2.2.2 ({()} : Finset Unit) (fun _ => f) (fun _ => s)
    (fun _ => k) (fun _ => v) (fun _ _ => sp) (fun _ _ => dv) (fun _ _ => per) (by simpa using cap)
  simp only [prod_singleton] at clear
  by_contra nz
  change coeff (u*Q) ((∏ z ∈ A, w z) * periodic s k v) ≠ 0 at nz
  rw [← mul_prod_erase _ _ ja,mul_right_comm,coeff_mul] at nz
  obtain ⟨z,hz,nz⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨left,right⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨y,sum,good⟩ := extract _ _ _ right
  have above : (↑(u*Q):ℝ) ≥ (Q:ℝ)^ρ*Q := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)
  apply above.not_gt
  apply bound M
  change u*Q ≤ ∑ i ∈ A, (cat.P (M.H i)).natDegree*M.H i
  rw [← add_sum_erase _ _ ja,← mem_antidiagonal.mp hz,← sum]
  exact Nat.add_le_add (by rw [mul_comm]; exact clear _ left) (sum_le_sum
    (fun i hi => (Wsupport (good i hi)).2))
end
end I4Descenso
