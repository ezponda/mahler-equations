import WindowAssignmentCosts
import WindowIsolationScale

/-! The scale margins of §§4–5 are compatible with the mesh
produced by the cover, with the height exponent fixed first. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

theorem windowChooseParameters (d D l : ℕ) (degree : d ≤ D) (many : 2 ≤ l)
    (Δ : ℝ) (Δp : 0 < Δ) :
    ∃ (ρ δmax : ℝ), 0 < ρ ∧ 0 < δmax ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
        let σ := ρ+δ
        let γ := (2*(D:ℝ)+2)*ρ
        let ε := ρ
        let ω := δ/(8*(l:ℝ))
        let m := δ/(4*((l:ℝ)+1))
        σ+γ+ε < Δ ∧ ω+γ+ε < 1 ∧ (d:ℝ)*ρ+(D:ℝ)*σ+ω < γ ∧
        0 < ω ∧ ω < m ∧ 0 < m ∧ m < 1-δ ∧
        (l:ℝ)*δ < ρ/2 ∧ (((l-1:ℕ):ℝ)*δ) < ρ ∧
        ρ < 1 ∧ 1+ρ < 2 := by
  let U := min (1:ℝ) Δ
  let ρ := U/(200*((D:ℝ)+1))
  let δmax := ρ/(20*((l:ℝ)+1)*((D:ℝ)+1))
  have Up : 0 < U := lt_min zero_lt_one Δp
  have ρp : 0 < ρ := by dsimp [ρ]; positivity
  have δmp : 0 < δmax := by dsimp [δmax]; positivity
  refine ⟨ρ,δmax,ρp,δmp,?_⟩
  intro δ δp δcap
  dsimp only
  have lp : (2:ℝ) ≤ l := by exact_mod_cast many
  have dp : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have dim : (d:ℝ) ≤ D := by exact_mod_cast degree
  have small : 20*((l:ℝ)+1)*((D:ℝ)+1)*δ ≤ ρ := by
    have le' := (le_div_iff₀ (show 0 < 20*((l:ℝ)+1)*((D:ℝ)+1) by positivity)).mp δcap
    exact (mul_comm _ δ).trans_le le'
  have ld : (l:ℝ)*δ ≤ ρ/20 := by
    have lower : (l:ℝ) ≤ ((l:ℝ)+1)*((D:ℝ)+1) := calc
      _ ≤ (l:ℝ)+1 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
    have q := mul_le_mul_of_nonneg_right lower
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) δp.le)
    nlinarith
  have Dd : (D:ℝ)*δ ≤ ρ/20 := by
    have lower : (D:ℝ) ≤ ((l:ℝ)+1)*((D:ℝ)+1) := calc
      _ ≤ (D:ℝ)+1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
    have q := mul_le_mul_of_nonneg_right lower
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) δp.le)
    nlinarith
  have δρ : δ ≤ ρ/20 := by
    have q := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ l by linarith) δp.le
    linarith
  have ωδ : δ/(8*(l:ℝ)) ≤ δ :=
    div_le_self δp.le (by linarith)
  have contact : 200*((D:ℝ)+1)*ρ = U := by
    dsimp [ρ]
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  have U1 : U ≤ 1 := min_le_left _ _
  have UΔ : U ≤ Δ := min_le_right _ _
  have ρ1 : ρ < 1 := by nlinarith
  have mp : 0 < δ/(4*((l:ℝ)+1)) := by positivity
  have mδ : δ/(4*((l:ℝ)+1)) ≤ δ := div_le_self δp.le (by linarith)
  have ωm : δ/(8*(l:ℝ)) < δ/(4*((l:ℝ)+1)) :=
    div_lt_div_of_pos_left δp (by positivity) (by linarith)
  have lm : (((l-1:ℕ):ℝ)) ≤ (l:ℝ) := by exact_mod_cast Nat.sub_le l 1
  refine ⟨?_,?_,?_,by positivity,ωm,mp,?_,?_,?_,ρ1,by linarith⟩
  · nlinarith
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right dim ρp.le]
  · linarith
  · linarith
  · linarith [mul_le_mul_of_nonneg_right lm δp.le]

/-- Every present box exceeds the window radius at the same scale,
including small boxes whose minimum size comes from the mesh. -/
theorem TaggedCoverAt.windowRadiusBelowBoxes {S : Alphabet} {I : Type} [Fintype I]
    {J : ℕ} {a : I → S →₀ ℕ} {L δ m C₁ ω : ℝ} {K : ℕ}
    (cover : TaggedCoverAt S J a L δ m C₁ K) (large : 1 < L)
    (ωm : ω < m) (ω1 : ω < 1) (annulus : ∀ i, L ≤ (index S (a i) : ℝ)) :
    ∀ k ∈ windowBoxPositions S J a δ m, ⌊L^ω⌋₊ < windowBoxSize S a L δ m k := by
  intro k hk
  have nonneg : 0 ≤ L^ω := by positivity
  have lt : L^ω < (windowBoxSize S a L δ m k : ℝ) := by
    cases k with
    | inl c =>
      exact (Real.rpow_lt_rpow_of_exponent_lt large ωm).trans_le (cover.smallSize c hk).1
    | inr j =>
      have mem : j ∈ (univ : Finset (I × S)).filter (fun j => 0 < a j.1 j.2) :=
        inr_mem_disjSum.mp hk
      have low := (cover.nearSize j.1 j.2 (mem_filter.mp mem).2).1 j.1
      exact ((Real.rpow_lt_rpow_of_exponent_lt large ω1).trans_le
        (by simpa only [Real.rpow_one] using annulus j.1)).trans low
  exact_mod_cast (Nat.floor_le nonneg).trans_lt lt

end ArticleI.Manuscript
