import ArticleOne.I4ContactoAnglePrimitiveProfile
open ArticleI Real Finset
open scoped Classical
namespace I4Contacto.Angles

def rayDetExponent (f L A : ℕ) := (f+2)^2*(L+A+5)

def rayErrorExponent (C U : ℕ) := 40*C+U+10

theorem r4RayBudget {M f L A C n k : ℕ} (pM : 2 ≤ M) (many : f+1 ≤ M)
    (fac : (f+1).factorial ≤ M) (le : n ≤ f+1) (kLe : k ≤ n.factorial)
    (cap : rayDetExponent f L A < C) :
    let U := rayDetExponent f L A
    let B := rayErrorExponent C U
    ((((M^A)^n)^k:ℕ):ℝ) ≤ (M:ℝ)^(A*(f+1)*(f+1).factorial) ∧
      k*(M^A*M^(L+1))^n ≤ M^(3*C) ∧
      ((k*(M^A*M^(L+1))^n:ℕ):ℝ) ≤ (M:ℝ)^U ∧
      (n:ℝ)*((M:ℝ)^U*(1/(M:ℝ)^B)) ≤ 1/(M:ℝ)^(40*C) := by
  intro U B
  have kf := kLe.trans (Nat.factorial_le le)
  have kp := kf.trans fac
  have kpow : (k*(M^A*M^(L+1))^n) ≤ M^U := by
    rw [← pow_add,← pow_mul]
    refine (Nat.mul_le_mul_right _ kp).trans ?_
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by omega)
    have h : (A+(L+1))*n+1 ≤ (A+L+2)*(f+1) := by
      rw [← Nat.add_assoc A L 1]
      have j := Nat.mul_le_mul_left (A+L+1) le
      rw [show (A+L+2)*(f+1) = (A+L+1)*(f+1)+(f+1) by ring]
      omega
    refine h.trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul ?_ ?_)
    · exact (show f+1 ≤ f+2 by omega).trans
        (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
    · omega
  refine ⟨?_,kpow.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    by exact_mod_cast kpow,?_⟩
  · rw [← pow_mul,← pow_mul]
    have m := Nat.pow_le_pow_right (by omega : 0 < M)
      (Nat.mul_le_mul_left A (Nat.mul_le_mul le kf))
    push_cast
    simpa only [Nat.mul_assoc] using (show (M:ℝ)^(A*(n*k)) ≤ (M:ℝ)^(A*((f+1)*(f+1).factorial)) by exact_mod_cast m)
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h : (n:ℝ) ≤ (M:ℝ)^10 := by
    have r := Nat.pow_le_pow_right (by omega : 0 < M) (show 1 ≤ 10 by decide)
    rw [pow_one] at r
    exact_mod_cast ((le.trans many).trans r)
  change (n:ℝ)*((M:ℝ)^U*(1/(M:ℝ)^(40*C+U+10))) ≤ 1/(M:ℝ)^(40*C)
  rw [show 40*C+U+10 = ((40*C)+U)+10 by rfl,pow_add,pow_add]
  field_simp [p.ne']
  exact h
