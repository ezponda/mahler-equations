import Exact.Candidates
import Exact.Contact

/-! A choice of the cofactor budget with strict cardinality gain. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {ι : Type} [Fintype ι] {E : List ℤ} {s : Constants} {H M L k b d u T C : ℕ}

abbrev Digits (ι : Type) (E : List ℤ) (d L : ℕ) := Slots ι E d → Fin (2^L)
abbrev Codes (ι : Type) (s : Constants) (d T : ℕ) := Cube ι d → Pool s T

theorem cubeCard (ι : Type) [Fintype ι] (d : ℕ) : Fintype.card (Cube ι d) = d^(Fintype.card ι) := by
  simp [Cube]

theorem moreCodes {j : ℕ}
    (gain : (bits s (T+j)+1)*(d+u)^Fintype.card ι <
      L*E.length*d^Fintype.card ι + bits s T*d^Fintype.card ι) :
    Fintype.card (Codes ι s (d+u) (T+j)) <
      Fintype.card (Digits ι E d L × Codes ι s d T) := by
  simp only [Codes,Digits,Slots,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (bitHigh s (T+j)).le _)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bitLow s T) _))
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using gain

theorem capChoice (ι : Type) [Fintype ι] (s : Constants) (u : ℕ) (hb : 0 < b) :
    ∃ k d : ℕ, 0 < k ∧ 0 < d ∧ ∀ (E : List ℤ) (H M j : ℕ),
      k ≤ H → b ≤ M → H+1 ≤ 16*M^2*E.length → k*j ≤ H →
      ∃ T : ℕ, 4*H ≤ T ∧ Fintype.card (Codes ι s (d+u) (T+j)) <
        Fintype.card (Digits ι E d (M^2/b) × Codes ι s d T) := by
  obtain ⟨C,c⟩ := bitCap s
  let k := 128*b*(6*C+1)
  have kp : 0 < k := by unfold k;positivity
  obtain ⟨r,h⟩ := boxThreshold (Fintype.card ι) u k
  let d := r+1
  refine ⟨k,d,kp,by unfold d;omega,?_⟩
  intro E H M j kh bm den small
  let F (i : ℕ) := bits s (4*H+i*j)
  have bound (i : ℕ) (hi : i ≤ k) : F i ≤ 6*C*H := by
    have e := (Nat.mul_le_mul_right j hi).trans small
    have z := Nat.mul_le_mul_left C (show 4*H+i*j+1 ≤ 6*H by omega)
    exact (c _).trans (by nlinarith only [z])
  obtain ⟨i,hi,e⟩ := slowStep F kp (bound k le_rfl)
  refine ⟨4*H+i*j,by omega,moreCodes ?_⟩
  have a := tooManyInputs hb (show 0 < d^Fintype.card ι by unfold d;positivity)
    (show k = 128*b*(6*C+1) from rfl) kh (bitGain hb bm den)
    (h d (Nat.le_succ _)) (bound i hi.le) e
  simpa only [F,Nat.succ_mul,← add_assoc] using a

theorem slotBound (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (nd : E.Nodup) : E.length ≤ H+1 := by
  have sub : E.toFinset ⊆ Finset.Icc 0 (H:ℤ) := by
    intro x h
    exact Finset.mem_Icc.mpr (range x (List.mem_toFinset.mp h))
  have a := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,Int.card_Icc] at a
  omega

theorem slotSize (ι : Type) [Fintype ι] (d : ℕ) (hm : 0 < M) (hi : H ≤ 4^M)
    (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (nd : E.Nodup) :
    Fintype.card (Slots ι E d) ≤ 2^((Fintype.card (Cube ι d)+3)*M) := by
  let a := Fintype.card (Cube ι d)
  rw [Fintype.card_prod,Fintype.card_fin]
  have z : E.length ≤ 2^(2*M+1) := by
    rw [pow_succ,pow_mul,show 2^2=4 by decide]
    have := slotBound range nd
    have pos : 0 < 4^M := by positivity
    omega
  apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=a)).le z)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change a+(2*M+1) ≤ (a+3)*M
  nlinarith
end ArticleI
