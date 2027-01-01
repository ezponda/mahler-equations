import Exact.Diagonal

/-! A sequence of integer scales. The variable m only counts the
binary digits needed for the score threshold. -/
namespace ArticleI

theorem largeBinary (k : ℕ) (h : 16 ≤ k) : 6+129*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ];omega

theorem spreadBound (k : ℕ) (h : 16 ≤ k) :
    let W := gridWidth (2*k)
    let M := 2^(2^k)
    M^(W+W*W+2) ≤ (2:ℕ)^M := by
  let W := gridWidth (2*k)
  have wp : 2 ≤ W := by
    have := pow_pos (by decide : 0 < (2:ℕ)) (32*(2*k))
    unfold W gridWidth
    omega
  have large := largeBinary k h
  have e : W+W*W+2 ≤ 2^(6+128*k) := by
    have le := Nat.le_mul_of_pos_left W (show 0 < W by omega)
    have val : 2^(6+128*k) = 4*W*W := by
      unfold W gridWidth
      rw [show 6+128*k = 6+32*(2*k)+32*(2*k) by omega,pow_add,pow_add]
      ring
    rw [val,mul_assoc 4]
    omega
  change ((2:ℕ)^(2^k))^(W+W*W+2) ≤ 2^(2^(2^k))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left _ e).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem diagonalParameters (F s N : ℕ) :
    ∃ M m n : ℕ, N < M ∧ 2 ≤ M ∧ 0 < m ∧ 8*M^2 ≤ 2^m ∧
      210*(F*m) ≤ M ∧ 17*(9+3*(s+103)*(F*m)) < 4*2^n ∧
      M^(gridWidth n+gridWidth n*gridWidth n+2) ≤ 2^M := by
  let k := N+16+210*F*5+17*(9+3*(s+103)*(F*5))
  let r := 2^k
  let M := 2^r
  have a : k < r := Nat.lt_two_pow_self
  have b : r < M := Nat.lt_two_pow_self
  have base : 16 ≤ k := by unfold k;omega
  have l := largeBinary k base
  have p : r*r ≤ M := by
    unfold M r
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t : 3+2*r ≤ 5*r := by omega
  refine ⟨M,3+2*r,2*k,by unfold k at a;omega,by omega,by omega,?_,?_,?_,spreadBound k base⟩
  · rw [pow_add,mul_comm 2 r,pow_mul]
    exact le_rfl
  · have c : 210*F*5 ≤ r := by unfold k at a;omega
    apply (Nat.mul_le_mul_left 210 (Nat.mul_le_mul_left F t)).trans
    rw [← mul_assoc F,← mul_assoc 210,← mul_assoc 210]
    exact (Nat.mul_le_mul_right _ c).trans p
  · have c : 17*(9+3*(s+103)*(F*5)) ≤ r := by unfold k at a;omega
    have v := Nat.mul_le_mul_right r c
    have w : 9 ≤ 9*r := Nat.le_mul_of_pos_right _ (by omega)
    have low := Nat.mul_le_mul_left 17 (Nat.add_le_add w
      (Nat.mul_le_mul_left (3*(s+103)) (Nat.mul_le_mul_left F t)))
    have eq : 17*(9*r+3*(s+103)*(F*(5*r))) = 17*(9+3*(s+103)*(F*5))*r := by ring
    rw [eq] at low
    have f := low.trans v
    rw [two_mul k,pow_add]
    change _ < 4*(r*r)
    have pos := Nat.mul_pos (show 0 < r by omega) (show 0 < r by omega)
    omega

theorem commonTrialScale {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (F s N : ℕ) :
    ∃ (M H L m : ℕ) (rs : List Trial), N < M ∧ 2^M ≤ H ∧ H ≤ 4^M ∧
      H*M^100 ≤ L ∧ L < (H+1)*M^100 ∧ 0 < m ∧ 8*M^2 ≤ 2^m ∧
      rs.length = F*m ∧ 210*rs.length ≤ M ∧
      (∀ r ∈ rs, (∃ x, OnBand p q M L x r) ∧ RegularAngle M r) ∧
      rs.Pairwise (fun r t => 2*r.P*q*M^(s+100) < t.P) := by
  obtain ⟨M,m,n,hn,hm,ml,log,small,many,spread⟩ := diagonalParameters F s (N+p+q)
  let B := 2^M*M^100
  have mp : 0 < M := by omega
  have hb : M^36 ≤ B := (Nat.pow_le_pow_right mp (by decide : 36 ≤ 100)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨L,rs,lo,hi,num,good,apart⟩ := diagonalTrials hp hq ne (by omega) (by omega) hb
    (W:=gridWidth n) rfl (D:=gridWidth n*gridWidth n) le_rfl many
  have pos := pow_pos mp 100
  refine ⟨M,L/M^100,L,m,rs,by omega,(Nat.le_div_iff_mul_le pos).mpr lo,?_,
    Nat.div_mul_le_self _ _,?_,ml,log,num,num.symm ▸ small,good,apart⟩
  · apply Nat.le_of_mul_le_mul_right _ pos
    apply (Nat.div_mul_le_self _ _).trans
    apply hi.trans
    apply (Nat.mul_le_mul_left _ spread).trans
    unfold B
    rw [mul_right_comm,← mul_pow]
    exact le_rfl
  · rw [mul_comm]
    exact Nat.lt_mul_div_succ _ pos
end ArticleI
