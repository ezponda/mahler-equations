import ArticleOne.BConstruct
noncomputable section
namespace I6B

theorem bits_mono {m n : ℕ} (h : m ≤ n) : bits m ≤ bits n :=
  Nat.add_le_add_right (Nat.log_mono_right h) _

theorem bits_pow (z n : ℕ) : bits (z^n+1) ≤ bits z*n+2 := by
  have E : z^n ≤ 2^(bits z*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (bits_le z) _
  have P : 0 < 2^(bits z*n) := by positivity
  have H : z^n+1 < 2^(bits z*n+2) := by rw [pow_add]; omega
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) H)

def scale (a F e N B L u W : ℕ) :=
  32 + a + 2*F*e + N + B + u*L + bits W

theorem scale_estimate {Z a F e m B G W : ℕ}
    (big : 32 ≤ Z) (ha : a ≤ Z) (hf : 2*F*e ≤ Z) (hm : m ≤ Z) (hb : B ≤ Z)
    (hg : G ≤ Z) (hw : bits W ≤ Z) (pm : 0 < m) :
    B ≤ Z^6/m ∧ G ≤ Z^6 ∧ 2*F*e*overhead (Z^6) G W a*m ≤ Z^6 := by
  have pos : 1 ≤ Z := by omega
  have step (i j : ℕ) (h : i ≤ j) : Z^i ≤ Z^j := Nat.pow_le_pow_right pos h
  have H : bits (Z^6+1) ≤ (Z+1)*6+2 :=
    (bits_pow Z 6).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.log_le_self _ Z) 1)) _)
  have bd : overhead (Z^6) G W a ≤ Z^3 := by
    unfold overhead
    have mul := Nat.mul_le_mul ha (Nat.add_le_add_right hg 1)
    nlinarith [Nat.mul_le_mul_right (Z^2) big]
  refine ⟨(Nat.le_div_iff_mul_le pm).mpr ?_,hg.trans (by simpa using step 1 6 (by decide)),?_⟩
  · exact (Nat.mul_le_mul hb hm).trans (by simpa [sq] using step 2 6 (by decide))
  exact (Nat.mul_le_mul (Nat.mul_le_mul hf bd) hm).trans
    (by simpa [show Z*Z^3*Z = Z^5 by ring] using step 5 6 (by decide))

theorem scale_fit {a F e N B L u W m : ℕ} (pm : 0 < m) (small : m ≤ N) :
    let H := scale a F e N B L u W ^ 6
    B ≤ H/m ∧ u*L+(m-1) ≤ H ∧ 2*F*e*overhead H (u*L+(m-1)) W a*m ≤ H := by
  apply scale_estimate <;> first | exact pm | unfold scale; omega
end I6B
