import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
noncomputable section
namespace I4Dispersa.External
open Real Finset
def Logs (S : Finset ℕ) (A X : ℝ) :=
  ∀ T : ℝ, X ≤ T → ∀ u : S → ℤ, (∀ i, |(u i : ℝ)| ≤ T/log 2) →
    let Λ := ∑ i : S, (u i : ℝ)*log (i.val : ℝ)
    Λ ≠ 0 → exp (-(A*(1+log T))) ≤ |Λ|

variable {S : Finset ℕ}

theorem small (hs : ∀ i ∈ S, 2 ≤ i) (h : S.card ≤ 1) :
    ∃ A X, 0 ≤ A ∧ Logs S A X := by
  refine ⟨-log (log 2),1,?_,?_⟩
  · have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact neg_nonneg.mpr (log_nonpos (log_pos (by norm_num)).le (by linarith))
  intro T ht u _ Λ nz
  have p := log_pos (by norm_num : (1:ℝ)<2)
  have l : log (log 2) ≤ 0 := log_nonpos p.le (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have sub : Subsingleton ↥S := ⟨fun i j => Subtype.ext (card_le_one.mp h _ i.property _ j.property)⟩
  obtain ⟨i⟩ : Nonempty ↥S := by
    by_contra he
    let := not_nonempty_iff.mp he
    exact nz (by simp [Λ])
  have e : Λ = (u i : ℝ)*log (i.val : ℝ) := by
    unfold Λ
    exact sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => (ne (Subsingleton.elim _ _)).elim)
  have n : u i ≠ 0 := fun z => nz (by simp [e,z])
  have v : (1:ℝ) ≤ |(u i:ℝ)| := by exact_mod_cast Int.one_le_abs n
  have g := log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ i.val by exact_mod_cast hs _ i.property)
  rw [e,abs_mul,abs_of_pos (p.trans_le g)]
  apply le_trans (b:=log 2)
  · apply (le_trans _ (exp_log p).le)
    exact exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonpos_of_nonneg l (log_nonneg ht)])
  · nlinarith

theorem expZ (x : ℝ) (u : ℤ) : exp ((u:ℝ)*x) = exp x ^ u := by
  cases u with
  | ofNat n => simp [exp_nat_mul]
  | negSucc n => rw [Int.cast_negSucc,neg_mul,exp_neg,exp_nat_mul,zpow_negSucc]

def factor (n : ℕ) (H : ℝ) := (7/5:ℝ)*30^(n+3)*(n:ℝ)^5*H^n

/-- External rational product bound, with n^5 in place of n^4.5. -/
def ProductBound :=
  ∀ (I : Type) [Fintype I] (s : Finset I) (p : I → ℕ) (b : I → ℤ)
    (H B : ℝ), s.Nonempty → 1 ≤ H → 1 ≤ B →
    (∀ i ∈ s, 2 ≤ p i ∧ log (p i:ℝ) ≤ H ∧ b i ≠ 0 ∧ |(b i:ℝ)| ≤ B) →
    let z := ∏ i ∈ s, (p i:ℝ) ^ b i
    z ≠ 1 → exp (-(factor s.card H*(1+log (s.card*B)))) ≤ |z-1|

theorem specialize (mat : ProductBound) (hs : ∀ i ∈ S, 2 ≤ i) :
    ∃ A X, 0 ≤ A ∧ Logs S A X := by
  let H := 1 + ∑ i : S, log (i.val:ℝ)
  have h : 1 ≤ H := le_add_of_nonneg_right (sum_nonneg fun _ _ => log_natCast_nonneg _)
  have hp := zero_lt_one.trans_le h
  let K := ∑ n ∈ range (S.card+1), factor n H
  have fn (n : ℕ) : 0 ≤ factor n H := by unfold factor; positivity
  have kp : 0 ≤ K := sum_nonneg fun i _ => fn i
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  let c := 1+(S.card:ℝ)/log 2
  have cp : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have lc := log_nonneg cp
  refine ⟨K*(1+log c),1,by positivity,?_⟩
  intro T ht u hu Λ nz
  have tp := zero_lt_one.trans_le ht
  let b : S → ℤ := fun i => if Λ < 0 then u i else -u i
  let s := univ.filter (fun i => b i ≠ 0)
  have e : ∑ i ∈ s, (b i:ℝ)*log (i.val:ℝ) = -|Λ| := by
    rw [show s = univ.filter (fun i => b i ≠ 0) by rfl,
      sum_filter_of_ne (by intro i _ ne z; simp [z] at ne)]
    by_cases q : Λ < 0
    · rw [abs_of_neg q,neg_neg]; simp only [b,if_pos q]; rfl
    · rw [abs_of_nonneg (le_of_not_gt q)]
      simp only [b,if_neg q,Int.cast_neg,neg_mul,sum_neg_distrib]; rfl
  have neg := neg_neg_of_pos (abs_pos.mpr nz)
  have sn : s.Nonempty := by
    by_contra q
    rw [not_nonempty_iff_eq_empty.mp q,sum_empty] at e
    exact neg.ne e.symm
  have z : ∏ i ∈ s, (i.val:ℝ)^b i = exp (-|Λ|) := by
    rw [← e,exp_sum]
    apply prod_congr rfl
    intro i _
    rw [expZ,exp_log (by exact_mod_cast (by have := hs _ i.property; omega : 0 < i.val))]
  have bp : 1 ≤ T/log 2 := (le_div_iff₀ lp).mpr (by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have m := mat ↥S s Subtype.val b H (T/log 2) sn h bp (by
    intro i hi
    refine ⟨hs _ i.property,?_,(mem_filter.mp hi).2,?_⟩
    · exact (single_le_sum (f:=fun j : S => log (j.val:ℝ))
        (fun _ _ => log_natCast_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    · unfold b; split <;> simpa using hu i)
  have l := exp_lt_one_iff.mpr neg
  dsimp only at m
  rw [z] at m
  specialize m l.ne
  rw [abs_of_neg (sub_neg.mpr l)] at m
  apply le_trans _ (m.trans (by linarith [add_one_le_exp (-|Λ|)]))
  apply exp_le_exp.mpr
  apply neg_le_neg
  have sc : s.card ≤ S.card := by simpa using (card_le_univ s)
  have f : factor s.card H ≤ K := single_le_sum (fun n _ => fn n) (mem_range.mpr (Nat.lt_succ_of_le sc))
  have sp : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr sn
  have j := one_le_mul_of_one_le_of_one_le sp bp
  have k : (s.card:ℝ)*(T/log 2) ≤ c*T := by
    unfold c
    rw [add_mul,one_mul,mul_div_assoc',div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr sc) tp.le) lp.le).trans (le_add_of_nonneg_left tp.le)
  rw [mul_assoc K]
  apply mul_le_mul f _ (by have := log_nonneg j; positivity) kp
  have r := log_le_log (zero_lt_one.trans_le j) k
  rw [log_mul (zero_lt_one.trans_le cp).ne' tp.ne'] at r
  nlinarith [mul_nonneg lc (log_nonneg ht)]
theorem empty : ∃ A X, 0 ≤ A ∧ Logs ∅ A X := small (by simp) (by simp)
theorem singleton {p : ℕ} (hp : 2 ≤ p) : ∃ A X, 0 ≤ A ∧ Logs {p} A X :=
  small (by simpa) (by simp)
def MatveevQ :=
  ∀ (I : Type) [Fintype I] (s : Finset I) (p : I → ℕ) (b : I → ℤ)
    (H B : ℝ), s.Nonempty → 1 ≤ H → 1 ≤ B →
    (∀ i ∈ s, 2 ≤ p i ∧ log (p i:ℝ) ≤ H ∧ b i ≠ 0 ∧ |(b i:ℝ)| ≤ B) →
    let z := ∏ i ∈ s, (p i:ℝ) ^ b i
    z ≠ 1 → exp (-((7/5:ℝ)*30^(s.card+3)*(s.card:ℝ)^(4.5:ℝ)*H^s.card*(1+log (s.card*B)))) ≤ |z-1|

theorem weaken (mat : MatveevQ) : ProductBound := by
  intro I inst s p b H B sn h g v z nz
  apply le_trans _ (mat I s p b H B sn h g v nz)
  apply exp_le_exp.mpr
  apply neg_le_neg
  have sp : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr sn
  have l := log_nonneg (one_le_mul_of_one_le_of_one_le sp g)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp := zero_lt_one.trans_le h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le sp (by norm_num : (4.5:ℝ) ≤ (5:ℕ))

theorem fromMatveevQ (mat : MatveevQ) (hs : ∀ i ∈ S, 2 ≤ i) :
    ∃ A X, 0 ≤ A ∧ Logs S A X := specialize (weaken mat) hs
end I4Dispersa.External
