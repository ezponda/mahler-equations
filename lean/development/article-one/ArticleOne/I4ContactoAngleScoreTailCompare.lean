import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic
open Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def binomialMass (n k : ℕ) : ℝ := (n.choose k:ℝ)/(2:ℝ)^n

def binomialTail (n k : ℕ) : ℝ := ∑ j ∈ Icc k n, binomialMass n j

theorem binomialMass_nonneg (n k : ℕ) : 0 ≤ binomialMass n k := by unfold binomialMass; positivity

theorem binomialTail_nonneg (n k : ℕ) : 0 ≤ binomialTail n k :=
  sum_nonneg fun _ _ => binomialMass_nonneg _ _

theorem binomialTail_step {n k : ℕ} (hk : k ≤ n) :
    binomialTail n k = binomialMass n k + binomialTail n (k+1) := by
  unfold binomialTail
  rw [← insert_Icc_succ_left_eq_Icc hk,sum_insert (by simp)]
  rfl

theorem binomialMass_compare {n k : ℕ} {u : ℝ} (_hk : k ≤ n)
    (room : u*(k+1:ℝ) ≤ ((n-k:ℕ):ℝ)) :
    u*binomialMass n k ≤ binomialMass n (k+1) := by
  have eq : binomialMass n (k+1)*(k+1:ℝ) = binomialMass n k*((n-k:ℕ):ℝ) := by
    unfold binomialMass
    have e : (n.choose (k+1):ℝ)*(k+1:ℝ) = (n.choose k:ℝ)*((n-k:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    linear_combination e / (2:ℝ)^n
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<k+1 by positivity)
  rw [eq]
  nlinarith only [mul_le_mul_of_nonneg_right room (binomialMass_nonneg n k)]

theorem binomialMass_chain {n k L : ℕ} {r : ℝ} (pr : 0 ≤ r)
    (step : ∀ j, k ≤ j → j < k+L → r*binomialMass n j ≤ binomialMass n (j+1)) :
    ∀ i ≤ L, r^i*binomialMass n k ≤ binomialMass n (k+i) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have a := mul_le_mul_of_nonneg_left (ih (by omega)) pr
    have b := step (k+i) (by omega) (by omega)
    rw [pow_succ',mul_assoc]
    exact a.trans b

theorem binomialHazard {n k d : ℕ} (pd : 0 < d) (fit : k+200*d ≤ n)
    (ratios : ∀ j, k ≤ j → j < k+200*d →
      (1-1/(1000*(d:ℝ)))*binomialMass n j ≤ binomialMass n (j+1)) :
    binomialMass n k ≤ (1/(100*(d:ℝ)))*binomialTail n k := by
  let r := 1-1/(1000*(d:ℝ))
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from pd)
  have pe : 0 < 1000*(d:ℝ) := by positivity
  have pr : 0 ≤ r := by
    unfold r
    rw [sub_nonneg,div_le_one pe]
    linarith
  have chain := binomialMass_chain pr ratios
  have point (j : ℕ) (hj : j ∈ Ico k (k+200*d)) : (4/5:ℝ)*binomialMass n k ≤ binomialMass n j := by
    rw [mem_Ico] at hj
    let i := j-k
    have le : i ≤ 200*d := by dsimp [i];omega
    have e : k+i = j := by dsimp [i];omega
    have m := one_add_mul_sub_le_pow (show (-1:ℝ)≤r by linarith) i
    have fi : (i:ℝ) ≤ 200*d := by exact_mod_cast le
    have t : (4/5:ℝ) ≤ 1+i*(r-1) := by
      unfold r
      rw [show (1-1/(1000*(d:ℝ)))-1 = -(1/(1000*(d:ℝ))) by ring, mul_neg]
      have h := (div_le_iff₀ pe).mpr (show (i:ℝ) ≤ (1/5:ℝ)*(1000*(d:ℝ)) by linarith)
      rw [mul_one_div]
      linarith
    exact (mul_le_mul_of_nonneg_right (t.trans m) (binomialMass_nonneg n k)).trans (e ▸ chain i le)
  have sub : Ico k (k+200*d) ⊆ Icc k n := by
    intro j hj
    obtain ⟨l,u⟩ := mem_Ico.mp hj
    exact mem_Icc.mpr ⟨l,by omega⟩
  have s := (sum_le_sum point).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => binomialMass_nonneg n j))
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,Nat.cast_mul] at s
  rw [mul_comm (1/(100*(d:ℝ))),← div_eq_mul_one_div]
  apply (le_div_iff₀ (show 0 < 100*(d:ℝ) by positivity)).mpr
  unfold binomialTail
  nlinarith only [s, mul_nonneg (Nat.cast_nonneg d) (binomialMass_nonneg n k)]

theorem binomialTail_chain {n k L : ℕ} {r : ℝ} (pr : 0 ≤ r)
    (step : ∀ j, k ≤ j → j < k+L → r*binomialTail n j ≤ binomialTail n (j+1)) :
    ∀ i ≤ L, r^i*binomialTail n k ≤ binomialTail n (k+i) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have a := mul_le_mul_of_nonneg_left (ih (by omega)) pr
    have b := step (k+i) (by omega) (by omega)
    rw [pow_succ',mul_assoc]
    exact a.trans b

theorem binomialQuantileComparison {n k d : ℕ} {p : ℝ} (pd : 0 < d) (pp : 0 < p)
    (below : d+1 ≤ k) (above : k+d+200*d ≤ n)
    (quantile : binomialTail n k ≤ p) (prev : p < binomialTail n (k-1))
    (ratios : ∀ j, k-d ≤ j → j < k+d+200*d →
      (1-1/(1000*(d:ℝ)))*binomialMass n j ≤ binomialMass n (j+1)) :
    (9/10:ℝ)*p ≤ binomialTail n (k+d) ∧ binomialTail n (k-d) ≤ (11/10:ℝ)*p := by
  let r := 1-1/(100*(d:ℝ))
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from pd)
  have pe : 0 < 100*(d:ℝ) := by positivity
  have pr : 0 ≤ r := by unfold r;rw [sub_nonneg,div_le_one pe];linarith
  have step (j : ℕ) (lo : k-d ≤ j) (hi : j < k+d) :
      r*binomialTail n j ≤ binomialTail n (j+1) := by
    have z := binomialHazard pd (show j+200*d ≤ n by omega)
      (fun i l u => ratios i (by omega) (by omega))
    have e := binomialTail_step (show j ≤ n by omega)
    unfold r
    linarith only [z,e,show (1-1/(100*(d:ℝ)))*binomialTail n j =
      binomialTail n j-(1/(100*(d:ℝ)))*binomialTail n j by ring]
  have power (i : ℕ) (h : i ≤ d+1) : (49/50:ℝ) ≤ r^i := by
    have z := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ r by linarith) i
    refine le_trans ?_ z
    unfold r
    rw [show (1-1/(100*(d:ℝ)))-1 = -(1/(100*(d:ℝ))) by ring,mul_neg,mul_one_div]
    have hi : (i:ℝ) ≤ d+1 := by exact_mod_cast h
    have l := (div_le_iff₀ pe).mpr (show (i:ℝ) ≤ (1/50:ℝ)*(100*(d:ℝ)) by linarith)
    linarith
  constructor
  · have hi := binomialTail_chain (k:=k-1) (L:=d+1) pr
      (fun j l u => step j (by omega) (by omega)) (d+1) le_rfl
    rw [show k-1+(d+1)=k+d by omega] at hi
    have a := mul_le_mul_of_nonneg_right (power (d+1) le_rfl) (binomialTail_nonneg n (k-1))
    nlinarith only [a,hi,prev,pp]
  · have h := binomialTail_chain (k:=k-d) (L:=d) pr
      (fun j l u => step j l (by omega)) d le_rfl
    rw [Nat.sub_add_cancel (by omega)] at h
    have a := mul_le_mul_of_nonneg_right (power d (by omega)) (binomialTail_nonneg n (k-d))
    linarith only [a,h,quantile,pp]
