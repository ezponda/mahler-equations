import WindowGridInterval
import WindowActualProjection

/-! The arithmetic multipliers meet the hypotheses of polynomial
interpolation in each actual unit class at the same scale. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

def WindowResidue.ofUnit {f : ℕ} [NeZero f] (a : (ZMod f)ˣ) : WindowResidue f :=
  ⟨⟨a.val.val,ZMod.val_lt _⟩,(ZMod.isUnit_iff_coprime a.val.val f).mp
    (by simpa only [ZMod.natCast_zmod_val] using a.isUnit)⟩

theorem WindowSlotGrid.projectionNodes {S : Alphabet} {I A : Type} [Fintype A]
    {Q : I → ℕ} {H : A → ℕ} {regular : Finset I} {f F B D : ℕ} [NeZero f]
    {L ρ δ : ℝ} (grid : WindowSlotGrid S Q H regular f F B (D+1) L ρ δ)
    (i : I) (hi : i ∈ regular) (large : 1 < L) (ρp : 0 ≤ ρ)
    (lower : ∀ a j, (2*((D+1:ℕ):ℝ)+1)*L^ρ ≤ (grid.u i a j:ℝ)) :
    let U := (2*((D+1:ℕ):ℝ)+1)*L^ρ
    let gap := 1/(2*((D+1:ℕ):ℝ)+1)
    let u (a : (ZMod f)ˣ) (j : Fin (D+1)) := grid.u i (WindowResidue.ofUnit a) j
    1 ≤ U ∧ 0 < gap ∧ (∀ a j, (u a j:ℝ)/U ∈ Set.Icc 1 2) ∧
    (∀ a j j', j ≠ j' → gap ≤ ‖(u a j:ℝ)/U-(u a j':ℝ)/U‖) ∧
    ∀ a j, 0 < u a j ∧ u a j ≡ a.val.val [MOD f] := by
  intro U gap u
  have coeff : 0 < 2*((D+1:ℕ):ℝ)+1 := by positivity
  have U1 : 1 ≤ U := by
    apply one_le_mul_of_one_le_of_one_le _ (Real.one_le_rpow large.le ρp)
    linarith [Nat.cast_nonneg (α := ℝ) (D+1)]
  have Up : 0 < U := zero_lt_one.trans_le U1
  refine ⟨U1,div_pos zero_lt_one coeff,?_,?_,?_⟩
  · intro a j
    have cap := (grid.unit i hi (WindowResidue.ofUnit a) j).2.1
    refine ⟨(one_le_div Up).mpr (lower _ _),(div_le_iff₀ Up).mpr ?_⟩
    change (grid.u i (WindowResidue.ofUnit a) j:ℝ) ≤ 2*((2*((D+1:ℕ):ℝ)+1)*L^ρ)
    rw [← mul_assoc]
    exact cap
  · intro a j j' ne
    rcases lt_or_gt_of_ne ne with less|greater
    · have h := grid.separation i hi (WindowResidue.ofUnit a) j j' less
      exact h.trans (by rw [Real.norm_eq_abs,abs_sub_comm]; exact le_abs_self _)
    · have h := grid.separation i hi (WindowResidue.ofUnit a) j' j greater
      exact h.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  · intro a j
    exact ⟨Nat.cast_pos.mp (Up.trans_le (lower _ _)),
      (grid.unit i hi (WindowResidue.ofUnit a) j).2.2.1⟩

end ArticleI.Manuscript
