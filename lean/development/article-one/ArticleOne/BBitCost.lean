import ArticleOne.BBoxBound
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {α : K} {G H m a B C T : ℕ}

def bits (n : ℕ) := Nat.log 2 n + 1
theorem bits_le (n : ℕ) : n ≤ 2^bits n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

def overhead (H G C a : ℕ) := bits (H+1) + a*(G+1) + bits C + 3

theorem bit_bound (le : G ≤ H) (hc : C ≤ 2^a) (hb : B ≤ H/m) :
    2*((H+1)*(C^(H/m)*(2^B*C)) +
      (G+1)*(C^(G/m)*(T*2^((a+1)*(H/m)))))+1 ≤
        2^((a+1)*(H/m)+overhead H G T a) := by
  let Z := 2^((a+1)*(H/m)+(bits (H+1)+a*(G+1)+bits T))
  have p : 0 < Z := by unfold Z; positivity
  have E : (H+1)*(C^(H/m)*(2^B*C)) ≤ Z := by
    calc
      _ ≤ 2^bits (H+1)*((2^a)^(H/m)*(2^B*2^a)) := by
        exact Nat.mul_le_mul (bits_le _) (Nat.mul_le_mul (Nat.pow_le_pow_left hc _)
          (Nat.mul_le_mul_left _ hc))
      _ ≤ Z := by
        unfold Z
        simp only [← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        rw [add_mul,mul_add]; nlinarith
  have F : (G+1)*(C^(G/m)*(T*2^((a+1)*(H/m)))) ≤ Z := by
    calc
      _ ≤ 2^bits (H+1)*((2^a)^(G/m)*(2^bits T*2^((a+1)*(H/m)))) := by
        exact Nat.mul_le_mul ((Nat.add_le_add_right le 1).trans (bits_le _))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.mul_le_mul_right _ (bits_le _)))
      _ ≤ Z := by
        unfold Z
        simp only [← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have h := Nat.mul_le_mul_left a (Nat.div_le_self G m)
        rw [mul_add]; omega
  unfold overhead
  rw [← add_assoc _ _ 3,pow_add _ _ 3]
  change _ ≤ Z * 8
  omega

theorem output_cost (L : Lattice α) (le : G ≤ H) (hc : L.cost ≤ 2^a) (hb : B ≤ H/m) :
    (outputBox L m G H (2^B*L.cost) (T*2^((a+1)*(H/m)))).card ≤
      2^(L.e*((a+1)*(H/m)+overhead H G T a)) := by
  apply Finset.card_image_le.trans
  apply L.box_card.trans
  rw [mul_comm L.e, pow_mul 2 _ L.e]
  exact Nat.pow_le_pow_left (bit_bound le hc hb) _
end I6B
