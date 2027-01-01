import Article.Tails
namespace Offset

def width (d m : Nat) := 8*(1000*d)*m
def size (d m : Nat) := 16*(1000*d)*width d m

theorem upperRatio {a t : Nat} (i : Nat) (hi : 8*a*t+t ≤ i) :
    (8*a+1)*(16*a*t) ≤ (8*a+1)*i+8*a*(i+1) := by
  have e := Nat.mul_le_mul_left (8*a) hi
  rw [Nat.mul_add] at e
  rw [Nat.succ_mul (8*a),Nat.succ_mul (8*a),Nat.mul_succ (8*a) i,
    show 16*a*t = 8*a*t+8*a*t by rw [Nat.mul_assoc,Nat.mul_assoc 8];omega,Nat.mul_add]
  omega

theorem lowerRatio {a t : Nat} (ha : 4 ≤ a) (ht : 1 ≤ t) (i : Nat)
    (hi : i ≤ 8*a*t+3*t) :
    (a+1)*i+a*(i+1) ≤ (a+1)*(16*a*t) := by
  have e := Nat.mul_le_mul_left a hi
  rw [Nat.mul_add,Nat.mul_left_comm a 3] at e
  have h := Nat.mul_le_mul_right t ha
  have g : a ≤ a*t := Nat.le_mul_of_pos_right _ ht
  rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_succ,
    show 16*a*t = 8*a*t+8*a*t by rw [Nat.mul_assoc,Nat.mul_assoc 8];omega,Nat.mul_add]
  rw [Nat.mul_assoc 8 a t] at *
  omega

theorem leastCut (P : Nat → Prop) (b : Nat) (hb : P b) :
    ∃ k ≤ b, P k ∧ ∀ j < k, ¬ P j := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ j < b, P j
    · obtain ⟨j,hj,hp⟩ := h
      obtain ⟨k,hk,hp,hn⟩ := ih j hj hp
      exact ⟨k,by omega,hp,hn⟩
    · exact ⟨b,Nat.le_refl _,hb,fun j hj hp => h ⟨j,hj,hp⟩⟩

theorem threshold {d G m : Nat} (hd : 0 < d) (hg : 0 < G)
    (hm : 0 < m) (log : 8*G ≤ 2^m) :
    ∃ z : Int, 112*2^(size d m) ≤ 1000*G*tail (size d m) (z+2*d) ∧
      80*G*tail (size d m) (z+2*d) ≤ 11*2^(size d m) ∧
      80*G*tail (size d m) (z-2*d) ≤ 11*2^(size d m) := by
  let a := 1000*d
  let t := width d m
  let n := size d m
  let b := 8*a*t+t
  have ht : 8000*d ≤ t := by
    unfold t width
    rw [← Nat.mul_assoc 8 1000]
    exact Nat.le_mul_of_pos_right _ hm
  have near (k l : Nat) (h : k+l+400*d ≤ b+2*t) (hl : l ≤ 2*d) :
      99*upper n k ≤ 100*upper n (k+l) := by
    apply compareTail hd (gentle (u := 8*a*t+3*t) (fun i hi =>
      lowerRatio (a := a) (t := t) (by unfold a;omega) (by omega) i hi)) _ _ _ hl
    unfold b at h
    omega
  have far : 2^m*upper n (b+t) ≤ 2^n :=
    decayBlocks (by unfold a;omega : 0 < 8*a) (b := b) (n := n) upperRatio m
  have cut : 8*G*upper n (b+t+d) ≤ 2^n := Nat.le_trans
    (Nat.mul_le_mul log (upperMono _ (by omega : b+t ≤ b+t+d))) far
  obtain ⟨k,hk,le,lt⟩ := leastCut (fun i => 8*G*upper n (i+d) ≤ 2^n) (b+t) cut
  have low : 99*(2^n) ≤ 800*G*upper n (k+2*d) := by
    by_cases h : k = 0
    · subst k
      have u := near 0 (2*d) (by omega) (by omega)
      rw [upperZero] at u
      apply Nat.le_trans u
      exact Nat.mul_le_mul_right _ (by omega)
    have v := lt (k-1) (by omega)
    have u := near (k-1+d) (d+1) (by omega) (by omega)
    rw [show k-1+d+(d+1)=k+2*d by omega] at u
    have e := Nat.mul_le_mul_left (8*G) u
    rw [Nat.mul_left_comm (8*G) 99,Nat.mul_left_comm (8*G) 100] at e
    rw [Nat.mul_assoc 8] at e v
    rw [Nat.mul_assoc 8] at e
    rw [Nat.mul_assoc 800]
    omega
  have high : 80*G*upper n k ≤ 11*2^n := by
    have e := Nat.mul_le_mul_left G (near k d (by omega) (by omega))
    rw [Nat.mul_left_comm G 99,Nat.mul_left_comm G 100] at e
    rw [Nat.mul_assoc 8] at le
    rw [Nat.mul_assoc 80]
    omega
  refine ⟨2*((k+d:Nat):Int)-n,?_,?_,?_⟩
  · rw [show 2*((k+d:Nat):Int)-n+2*d = 2*((k+2*d:Nat):Int)-n by omega]
    change 112*2^n ≤ 1000*G*upper n (k+2*d)
    rw [Nat.mul_assoc 800] at low
    rw [Nat.mul_assoc 1000]
    omega
  · rw [show 2*((k+d:Nat):Int)-n+2*d = 2*((k+2*d:Nat):Int)-n by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (upperMono _ (by omega : k ≤ k+2*d))) high
  · rw [show 2*((k+d:Nat):Int)-n-2*d = 2*(k:Int)-n by omega]
    exact high
end Offset
