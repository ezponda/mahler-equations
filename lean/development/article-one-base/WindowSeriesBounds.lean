import Exact.Norm
import Exact.Growth
import Exact.SampleClearing

/-! Polynomial Taylor bounds in the given complex embedding. These
control the tails at all degrees beyond the held coefficient window. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset MvPolynomial

/-- A bound at every Taylor degree, including zero. -/
def TaylorBound (f : Series) (C : ℝ) (k : ℕ) :=
  ∀ n : ℕ, ‖component f n‖ ≤ C*((n:ℝ)+1)^k

theorem logGrowthTaylorBound {f : Series} (h : LogGrowth f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, TaylorBound f C k := by
  obtain ⟨s,k,h⟩ := h
  obtain ⟨B,hB,norm⟩ := weightEstimates s
  obtain ⟨a,ha⟩ := exists_nat_gt B
  have Bp : 0 ≤ B := by linarith
  have cap : B ≤ (2:ℝ)^a := ha.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  let d := a*k
  refine ⟨(2:ℝ)^d,by positivity,d,?_⟩
  intro n
  let t := (Nat.log 2 (n+1)).succ
  have nz : n < 2^t := (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have size : (2:ℝ)^t ≤ 2*((n:ℝ)+1) := by
    have e : (2:ℝ)^(Nat.log 2 (n+1)) ≤ (n:ℝ)+1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    exact (by
      dsimp [t]
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left e (by norm_num))
  calc
    ‖component f n‖ ≤ B^(k*t) := (norm _ _ (h t n nz)).1
    _ ≤ ((2:ℝ)^a)^(k*t) := pow_le_pow_left₀ Bp cap _
    _ = ((2:ℝ)^t)^d := by simp only [← pow_mul,d]; congr 1; ac_rfl
    _ ≤ (2*((n:ℝ)+1))^d := pow_le_pow_left₀ (by positivity) size _
    _ = _ := mul_pow _ _ _

theorem solutionTaylorBound {S : Alphabet} {f : Series} (hf : SolutionOn S f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, TaylorBound f C k :=
  logGrowthTaylorBound (growthSolution hf)

namespace TaylorBound

theorem add {f g : Series} {C D : ℝ} {a b : ℕ}
    (h : TaylorBound f C a) (l : TaylorBound g D b) (C0 : 0 ≤ C) (D0 : 0 ≤ D) :
    TaylorBound (f+g) (C+D) (max a b) := by
  intro n
  unfold component
  rw [map_add,map_add]
  have one : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (norm_add_le _ _).trans ((add_le_add
    ((h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_left _ _)) C0))
    ((l n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_right _ _)) D0))).trans_eq
      (by ring))

theorem mul {f g : Series} {C D : ℝ} {a b : ℕ}
    (h : TaylorBound f C a) (l : TaylorBound g D b) (C0 : 0 ≤ C) (D0 : 0 ≤ D) :
    TaylorBound (f*g) (C*D) (a+b+1) := by
  intro n
  have count : (antidiagonal n).card ≤ n+1 := by
    rw [← card_range (n+1)]
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      have eq := mem_antidiagonal.mp hp
      exact mem_range.mpr (by omega)
    · intro p hp q hq same
      apply Prod.ext same
      have eq := mem_antidiagonal.mp hp
      have eq' := mem_antidiagonal.mp hq
      omega
  change ‖embed (PowerSeries.coeff n (f*g))‖ ≤ _
  rw [PowerSeries.coeff_mul,map_sum]
  apply (norm_sum_le _ _).trans
  have each (p : ℕ × ℕ) (hp : p ∈ antidiagonal n) :
      ‖embed (PowerSeries.coeff p.1 f*PowerSeries.coeff p.2 g)‖ ≤ C*D*((n:ℝ)+1)^(a+b) := by
    rw [map_mul,norm_mul]
    have eq := mem_antidiagonal.mp hp
    have f1 : (p.1:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (show p.1+1 ≤ n+1 by omega)
    have g1 : (p.2:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (show p.2+1 ≤ n+1 by omega)
    have hf := (h p.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) f1 _) C0)
    have hg := (l p.2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g1 _) D0)
    exact (mul_le_mul hf hg (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ]
  have realCount : ((antidiagonal n).card:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast count
  exact (mul_le_mul_of_nonneg_right realCount
    (show 0 ≤ C*D*((n:ℝ)+1)^(a+b) by positivity)).trans_eq (by ring)

end TaylorBound

theorem polynomialTaylorBound {S : Alphabet} {J : Type} {g : J → Series}
    (sol : ∀ j, SolutionOn S (g j)) (P : MvPolynomial J K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, TaylorBound (aeval g P) C k := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      refine ⟨‖embed a‖,norm_nonneg _,0,fun n => ?_⟩
      change ‖embed (PowerSeries.coeff n (aeval g (C a)))‖ ≤ _
      rw [aeval_C]
      simp only [PowerSeries.algebraMap_apply,PowerSeries.coeff_C,pow_zero,mul_one]
      split
      · exact le_rfl
      · simpa only [map_zero,norm_zero] using norm_nonneg (embed a)
  | add P Q a b =>
      obtain ⟨C,c,k,h⟩ := a
      obtain ⟨D,d,l,j⟩ := b
      exact ⟨C+D,add_nonneg c d,max k l,by rw [map_add]; exact h.add j c d⟩
  | mul_X P i a =>
      obtain ⟨C,c,k,h⟩ := a
      obtain ⟨D,d,l,j⟩ := solutionTaylorBound (sol i)
      exact ⟨C*D,mul_nonneg c d,k+l+1,by rw [map_mul,aeval_X]; exact h.mul j c d⟩

end ArticleI.Manuscript
