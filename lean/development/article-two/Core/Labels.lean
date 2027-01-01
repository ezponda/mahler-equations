import Core.Statements
import Mathlib.Data.Fintype.Pi

namespace II105
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Every path word uses at most h letters. Each relative label therefore
lies in this box of exponent counts, whose image collects repetitions. -/
noncomputable def labelBox (a : ι → ℕ) (n h : ℕ) : Finset ℕ :=
  (univ : Finset (ι → Fin (h+1))).image (fun e => n * ∏ j, a j^(e j).val)

theorem labelBox_card (a : ι → ℕ) (n h : ℕ) :
    (labelBox a n h).card ≤ (h+1)^Fintype.card ι := by
  exact card_image_le.trans_eq (by simp)

theorem labelBox_mem (a : ι → ℕ) (n h : ℕ) (e : ι → ℕ) (he : ∀ i, e i ≤ h) :
    n * ∏ j, a j^e j ∈ labelBox a n h :=
  mem_image.mpr ⟨fun i => ⟨e i,Nat.lt_succ_of_le (he i)⟩,mem_univ _,rfl⟩

theorem path_bound (a : ι → ℕ) (e : ι → ℕ) (n L h : ℕ)
    (hL : 1 ≤ L) (ha : ∀ i, a i ≤ L) (he : ∑ i, e i ≤ h) :
    n * ∏ i, a i ^ e i ≤ n * L^h := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ i, L^e i := Finset.prod_le_prod (fun i _ => Nat.pow_le_pow_left (ha i) _)
    _ = L ^ (∑ i, e i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L^h := Nat.pow_le_pow_right (by omega) he

end II105
