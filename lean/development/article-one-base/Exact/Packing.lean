import Exact.Lattice

/-! A dyadic deficit inequality. This weaker exponent suffices when
the lattice spacing itself is proportional to log M. -/
namespace ArticleI
open Finset
def energy (box : Finset Cell) (s : Finset Tile) (k : ℕ) :=
  (holes box s).card + ∑ t ∈ s, min (4*k) t.leg * t.leg

theorem singleDeficit (k l : ℕ) :
    17 * (min (4*(2*k)) l * l) + 16 * (min k l * min k l) ≤
    33 * (min (4*k) l * l) + 16 * (k*(l-2*k)) := by
  by_cases h : 4*k ≤ l
  · rw [min_eq_left h,min_eq_left (show k ≤ l by omega),Nat.mul_sub]
    have a := Nat.mul_le_mul_right l (min_le_left (4*(2*k)) l)
    have b := Nat.mul_le_mul_left k h
    have d := Nat.mul_le_mul_left k (show 2*k ≤ l by omega)
    rw [← Nat.mul_assoc k 2, Nat.mul_comm k 2, Nat.mul_assoc] at d ⊢
    rw [Nat.mul_left_comm k 4] at b
    rw [Nat.mul_assoc 4, Nat.mul_assoc 2] at a
    rw [Nat.mul_assoc 2]
    omega
  · rw [min_eq_right (by omega : l ≤ 4*(2*k)),min_eq_right (by omega : l ≤ 4*k)]
    have a := Nat.mul_le_mul (min_le_right k l) (min_le_right k l)
    by_cases b : k ≤ l
    · have c := Nat.mul_le_mul b (Nat.sub_le l (2*k))
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : l ≤ 2*k),Nat.mul_zero]
      omega

variable {box : Finset Cell} {s : Finset Tile}

theorem energyDoubles (h : Packing box s) (k : ℕ) :
    17 * energy box s (2*k) ≤ 33 * energy box s k := by
  have a := sum_le_sum (s:=s) (fun t _ => singleDeficit k t.leg)
  simp only [sum_add_distrib,← mul_sum] at a
  have b := stripTotal h k
  rw [← mul_sum] at b
  unfold energy
  omega

theorem energyBase (h : Packing box s) :
    energy box s 1 ≤ 17 * (holes box s).card := by
  have a : ∀ t ∈ s, min (4*1) t.leg*t.leg + 16*(min 1 t.leg*min 1 t.leg) ≤
      16*(1*(t.leg-2*1)) := by
    intro t ht
    have g := h.size t ht
    rw [min_eq_left (by omega : 4*1 ≤ t.leg),min_eq_left (by omega : 1 ≤ t.leg)]
    omega
  have b := sum_le_sum a
  simp only [sum_add_distrib,← mul_sum] at b
  have c := stripTotal h 1
  rw [← mul_sum] at c
  unfold energy
  omega

theorem energyCovers (h : Packing box s) {k : ℕ} (size : ∀ t ∈ s, t.leg ≤ 4*k) :
    box.card ≤ energy box s k := by
  have sub : s.biUnion tileCells ⊆ box := by
    intro z hz
    obtain ⟨t,ht,u⟩ := mem_biUnion.mp hz
    exact h.fits _ ht (mem_filter.mp u).1
  rw [← card_sdiff_add_card_eq_card sub,energy]
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro t ht
  rw [min_eq_right (size t ht)]
  exact (card_le_card (filter_subset _ _)).trans (cornerCard _ _)

theorem energyIterate (h : Packing box s) (n : ℕ) :
    17^n * energy box s (2^n) ≤ 33^n * energy box s 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ 17,pow_succ' 2,pow_succ' 33,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ (energyDoubles h _)).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 33 ih)

def gridWidth (n : ℕ) := 4*2^(32*n)

theorem latticePacking (h : Packing box s) (n : ℕ)
    (bound : ∀ t ∈ s, t.leg ≤ gridWidth n) :
    2^n * box.card ≤ 17 * 2^(32*n) * (holes box s).card := by
  have a := energyCovers (k:=2^(32*n)) h bound
  have b := (Nat.mul_le_mul_left _ a).trans (energyIterate h (32*n))
  have c := b.trans (Nat.mul_le_mul_left _ (energyBase h))
  have step : 2*33^32 ≤ (17:ℕ)^32*2^32 := by decide
  have g := Nat.pow_le_pow_left step n
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at g
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (33:ℕ)^(32*n))
  calc
    _ = 2^n*33^(32*n)*box.card := by ring
    _ ≤ 17^(32*n)*2^(32*n)*box.card := Nat.mul_le_mul_right _ g
    _ = 2^(32*n)*(17^(32*n)*box.card) := by ring
    _ ≤ 2^(32*n)*(33^(32*n)*(17*(holes box s).card)) := Nat.mul_le_mul_left _ c
    _ = _ := by ring
end ArticleI
