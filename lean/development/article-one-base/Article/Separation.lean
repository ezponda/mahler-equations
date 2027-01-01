import Article.Threshold

/-! Specialization of the score construction to the common denominator scale.
No estimate on the score distribution remains a hypothesis. -/
namespace Offset
open Article.Phases Article.Density Mixed

theorem distortionPower {M n : Nat} (hm : 0 < M) (small : 210*n ≤ M) :
    20*(M+10)^n ≤ 21*M^n := by
  have aux (k : Nat) :
      M*(M+10)^k ≤ M*M^k + 10*k*(M+10)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have s := Nat.mul_le_mul_right (M+10) ih
      have t := Nat.pow_le_pow_left (by omega : M ≤ M+10) k
      have l : M*M^k ≤ (M+10)^(k+1) := by
        rw [Nat.pow_succ,Nat.mul_comm]
        exact Nat.mul_le_mul t (by omega)
      rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_add (M*M^k),Nat.mul_assoc M, Nat.mul_assoc (10*k),
        ← Nat.pow_succ,← Nat.pow_succ,Nat.mul_comm (M*M^k) 10] at s
      simp only [Nat.succ_eq_add_one] at s
      rw [Nat.mul_succ 10,Nat.add_mul]
      omega
  apply Nat.le_of_mul_le_mul_left _ hm
  have a := aux n
  have b := Nat.mul_le_mul_right ((M+10)^n) small
  rw [Nat.mul_assoc 210] at b
  rw [Nat.mul_assoc 10] at a
  rw [Nat.mul_left_comm M 20,Nat.mul_left_comm M 21]
  omega

theorem pairNumerics {G M n A B Y Z : Nat} (hm : 0 < M) (small : 210*n ≤ M)
    (hy : 80*G*Y ≤ 11*2^n) (hz : 80*G*Z ≤ 11*2^n)
    (h : (4*M)^n*A ≤ (M+10)^n*B*(Y*Z)) : 1000*G*G*A ≤ 20*B := by
  have k := Nat.mul_le_mul (distortionPower hm small) (Nat.mul_le_mul hy hz)
  have t := Nat.mul_le_mul_left (20*80*80*G*G) h
  have w := Nat.mul_le_mul_right B k
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) (Nat.mul_pos (by decide : 0 < 4) hm))
  have p : 128000*((4*M)^n*(G*G*A)) ≤ 2541*((4*M)^n*B) := by
    calc
      _ = 20*80*80*G*G*((4*M)^n*A) := by rw [show 128000=20*80*80 by decide];ac_rfl
      _ ≤ _ := t
      _ = 20*(M+10)^n*(80*G*Y*(80*G*Z))*B := by ac_rfl
      _ ≤ _ := w
      _ = _ := by
        rw [show 2541=21*11*11 by decide,show 4=2*2 by decide,Nat.mul_pow,Nat.mul_pow]
        ac_rfl
  rw [show (4*M)^n*(1000*G*G*A)=1000*((4*M)^n*(G*G*A)) by ac_rfl,Nat.mul_left_comm _ 20]
  omega

theorem finiteGap {p q C b L M d J B m : Nat}
    (pp : 0 < p) (qq : 0 < q) (hm : 0 < M) (hd : 0 < d)
    (rs : Sample) (xs hs : List Int)
    (distinct : xs.Nodup) (len : hs.length = 2*M^2)
    (range : ∀ h : Int, h ∈ hs ↔ h.natAbs ≤ M^2 ∧ h ≠ 0)
    (bp : 0 < B) (big : ∀ r ∈ rs, B ≤ r.P*r.Q)
    (ml : 0 < m) (log : 8*M^2 ≤ 2^m) (num : rs.length = size d m)
    (small : 210*rs.length ≤ M) (hc : 12000*d*J ≤ M) (hl : M^100 * L ≤ J*B)
    (spacing : Spaced p q C b (M^44) rs)
    (ad : ∀ r ∈ rs, Admissible M (r.P*r.Q) (r.A*r.Q)) :
    ∃ E : List Int, E ⊆ xs ∧ E.Nodup ∧ xs.length ≤ 16 * M^2 * E.length ∧
      ∀ x y a t, x ∈ E → y ∈ E → Shifts p q C b L d a → Shifts p q C b L d t →
        x+a ≠ y+t → M^2 < (y+t-(x+a)).natAbs := by
  obtain ⟨z,low,hi,lo⟩ := threshold hd (Nat.pow_pos hm) ml log
  rw [← num] at low hi lo
  have pos : ∀ r ∈ rs, 0 < r.P*r.Q := fun r hr => Nat.lt_of_lt_of_le bp (big r hr)
  have nonempty : multipliers (M^44) ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [multipliers,List.length_map,List.length_range,List.length_nil] at this
    have := Nat.pow_pos (n := 44) hm
    omega
  have bound : ∀ u ∈ multipliers (M^44), u ≤ M^44 := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact List.mem_range.mp hi
  apply scaledGap (z := z) pp qq hm rs _ xs hs nonempty bound distinct len
    (fun h a b => (range h).mpr ⟨a,b⟩) bp big (by omega) hc hl spacing
  · intro x _
    have cut := batchTail (M^44) rs pos x (z+2*d)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos rs.length)
    rw [Nat.mul_left_comm _ 112,Nat.mul_left_comm _ (1000*M^2)]
    change 112*(2^rs.length*(batch (M^44) rs).length) ≤
      1000*M^2*(2^rs.length*count (batch (M^44) rs) (atLeast x (z+2*d)))
    rw [cut,Nat.mul_comm (batch _ _).length,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ low
  · intro x _ h hr
    obtain ⟨hh,hz⟩ := (range h).mp hr
    exact pairNumerics hm small hi lo (batchJoint hm rs pos ad x h hz hh _ _)
end Offset
