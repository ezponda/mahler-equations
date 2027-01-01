import ArticleOne.I4ContactoWindows
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto.Effective

lemma dimStep (t d : ℕ) :
    (t+1+d).choose d*(t+1) = (t+d).choose d*(t+1+d) := by
  rw [show t+1+d=t+d+1 by omega,Nat.choose_mul_succ_eq,show t+d+1-d=t+1 by omega]

lemma dimLoss (t : ℕ) {u d : ℕ} (du : u ≤ d) :
    d*(t+d).choose d ≤ d*(t+(d-u)).choose (d-u)+t*u*(t+d).choose d := by
  induction t with
  | zero => simp
  | succ t ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
    rw [add_mul,mul_assoc d,dimStep,mul_assoc d,dimStep,mul_assoc (_*u),dimStep]
    have mon : (t+(d-u)).choose (d-u) ≤ (t+d).choose d := by
      rw [← Nat.choose_symm_add,← Nat.choose_symm_add]
      exact Nat.choose_le_choose _ (by omega)
    have h := Nat.mul_le_mul_right (t+1+d) ih
    have e : t+1+(d-u)+u=t+1+d := by omega
    have m := Nat.mul_le_mul_left u (Nat.mul_le_mul (Nat.le_add_left d (t+1)) mon)
    nlinarith only [h,m,congrArg (fun z => d*(t+(d-u)).choose (d-u)*z) e]

theorem chooseDegree (I : Type) [Fintype I] (u : ℕ) {A r : ℝ} (pa : 0 ≤ A) (pr : 0 < r) :
    ∃ d ≥ u, A*(1-(dimAt I (d-u):ℝ)/dimAt I d) < r := by
  obtain ⟨n,h⟩ := exists_nat_gt (A*Fintype.card I*u/r)
  let d := n+u+1
  have du : u ≤ d := by unfold d;omega
  have pd : 0 < (d:ℝ) := by unfold d; positivity
  have pc : 0 < (dimAt I d:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left d (Fintype.card I))
  have b : (d:ℝ)*dimAt I d ≤ d*(dimAt I (d-u):ℝ)+Fintype.card I*(u:ℝ)*dimAt I d := by
    exact_mod_cast dimLoss (Fintype.card I) du
  have l := (div_lt_iff₀ pr).mp (h.trans_le (show (n:ℝ) ≤ d by exact_mod_cast (show n ≤ d by unfold d;omega)))
  refine ⟨d,du,?_⟩
  apply lt_of_mul_lt_mul_left _ pd.le
  rw [← mul_assoc,show 1-(dimAt I (d-u):ℝ)/dimAt I d = ((dimAt I d:ℝ)-dimAt I (d-u))/dimAt I d by rw [sub_div,div_self pc.ne']]
  rw [← mul_div_assoc,div_lt_iff₀ pc]
  nlinarith only [mul_le_mul_of_nonneg_left b pa,mul_lt_mul_of_pos_right l pc]
