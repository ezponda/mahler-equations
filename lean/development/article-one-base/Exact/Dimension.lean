import Exact.RowCount

/-! A single strict dimension comparison uniform in the z-degree.
The index r in Blocks is one less than the number of private variables. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]

theorem dependence {δ τ : Type} [Fintype δ] [Fintype τ] (f : δ → A) (g : τ → A)
    (bound : Fintype.card τ < Fintype.card δ)
    (mem : ∀ i, f i ∈ Submodule.span K (Set.range g)) :
    ∃ c : δ → K, (∑ i, c i • f i) = 0 ∧ ∃ i, c i ≠ 0 := by
  by_contra! h
  have li := Fintype.linearIndependent_iff.mpr h
  have sub : Submodule.span K (Set.range f) ≤ Submodule.span K (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem _
  have : FiniteDimensional K (Submodule.span K (Set.range g)) := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have low := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li] at low
  have e := low.trans (finrank_span_le_card _)
  rw [Set.toFinset_card] at e
  exact bound.not_ge (e.trans (Fintype.card_range_le _))

abbrev Columns (δ : Type) (m N : ℕ) := Fin (N+1) × (δ → Fin (m+1))

theorem countAdvantage (a r k d W : ℕ) (hk : k = a+(r+1)) :
    ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ,
    let R := k*(r+1)
    let B := R*m*W
    (N+N+1)*((B*d+1)^a * (((r+1)*d)^(k+1) * (B+1)^((k+1)*r))) <
      (N+1)*(m+1)^R := by
  let R := k*(r+1)
  let C := (R*W*d+1)^a * (((r+1)*d)^(k+1) * (R*W+1)^((k+1)*r))
  let m := 2*C+1
  refine ⟨m,by unfold m;omega,?_⟩
  intro N
  let B := R*m*W
  have s : B*d+1 ≤ (R*W*d+1)*(m+1) := by unfold B; nlinarith [Nat.zero_le (R*W*d)]
  have t : B+1 ≤ (R*W+1)*(m+1) := by unfold B; nlinarith
  have ex : R = a+(k+1)*r+1 := by unfold R; nlinarith
  calc
    _ ≤ (2*(N+1))*(((R*W*d+1)*(m+1))^a *
        (((r+1)*d)^(k+1) * ((R*W+1)*(m+1))^((k+1)*r))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.pow_le_pow_left s _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)))
    _ = (N+1)*((m+1)^(a+(k+1)*r))*(2*C) := by
      unfold C
      rw [mul_pow,mul_pow (R*W+1),pow_add]
      ring
    _ < (N+1)*((m+1)^(a+(k+1)*r))*(m+1) :=
      Nat.mul_lt_mul_of_pos_left (by unfold m;omega) (by positivity)
    _ = (N+1)*(m+1)^R := by rw [ex,pow_succ (m+1) (a+_),mul_assoc]

theorem rowAdvantage (Y : Type) [Fintype Y] (r k d W : ℕ) (hk : k = Fintype.card Y+(r+1)) :
    ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ,
    let B := Fintype.card (Blocks k r)*m*W
    Fintype.card (RowCodes Y (k+1) r d B (N+N) (B*d)) <
      Fintype.card (Columns (Blocks k r) m N) := by
  obtain ⟨m,p,h⟩ := countAdvantage _ r k d W hk
  refine ⟨m,p,fun N => ?_⟩
  dsimp only
  rw [rowCard]
  simp only [Columns,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Blocks]
  exact h N
end ArticleI
