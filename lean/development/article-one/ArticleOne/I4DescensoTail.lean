import ArticleOne.I4DescensoScalarFib
import Mathlib.Data.Nat.Factorization.Basic
namespace I4Descenso.Fib
open Real Finset
open scoped Classical
noncomputable section

def ray (a : ℕ) := Set.range fun j : ℕ => a * 2^j
def term (T : Set ℕ) (n : ℕ) : ℝ := if n ∈ T then (n.fib : ℝ)⁻¹ else 0

theorem onRay {a n : ℕ} (hn : n ∈ ray a) (ha : 0 < a) (he : Even a) :
    Even n ∧ 0 < n ∧ a ≤ n := by
  obtain ⟨j,rfl⟩ := hn
  exact ⟨he.mul_right _,by positivity,Nat.le_mul_of_pos_right _ (by positivity)⟩

theorem raySum (a : ℕ) (ha : 0 < a) (he : Even a) :
    HasSum (term (ray a)) (√5 * H a) := by
  have odd (n : ℕ) : o (ray a) n = 0 := by
    unfold o
    split
    · next h => exact (h.2 (onRay h.1 ha he).1).elim
    · rfl
  have cc (n : ℕ) : c (ray a) n = if n ∈ ray a then 1 else 0 := by
    unfold c
    by_cases h : n ∈ ray a
    · obtain ⟨e,p,_⟩ := onRay h ha he
      simp [h,e,p]
    · simp [h]
  have sh (n : ℕ) : (Even n ∧ n/2 ∈ ray a) ↔ n ∈ ray a ∧ n ≠ a := by
    constructor
    · rintro ⟨⟨k,hk⟩,j,hj⟩
      change a * 2^j = n/2 at hj
      have := Nat.le_mul_of_pos_right a (show 0 < 2^j by positivity)
      exact ⟨⟨j+1,by dsimp; rw [pow_succ,← mul_assoc]; omega⟩,by omega⟩
    · rintro ⟨⟨j,rfl⟩,ne⟩
      cases j with
      | zero => simp at ne
      | succ j =>
        dsimp
        rw [pow_succ,← mul_assoc,mul_comm _ 2]
        exact ⟨even_two_mul _,j,by simp⟩
  have wt (n : ℕ) : weight (ray a) n = if n = a then 1 else 0 := by
    have mem : a ∈ ray a := ⟨0,by simp⟩
    specialize sh n
    unfold weight shifted
    rw [cc,cc]
    split_ifs <;> grind
  have h := reciprocal (ray a)
  unfold term; simpa [odd,wt,ite_mul] using h

theorem translated (a : ℕ) (ha : 0 < a) (he : Even a) :
    ∃ q : ℚ, √5 * H a = q - √5 / 2 := by
  let y := goldenRatio^a
  have hy : 1 < y := one_lt_pow₀ one_lt_goldenRatio ha.ne'
  have conj : goldenConj^a = y⁻¹ := by
    rw [show goldenConj = -goldenRatio⁻¹ by rw [inv_goldenRatio,neg_neg],he.neg_pow,inv_pow]
  have diff : √5 * (a.fib:ℝ) = y-y⁻¹ := by
    rw [coe_fib_eq,conj,mul_div_cancel₀ _ (by positivity : √5 ≠ 0)]
  have sum : y+y⁻¹ = 2*((a+1).fib:ℝ) - a.fib := by
    have h := fib_succ_sub_goldenRatio_mul_fib a
    rw [conj] at h
    have g := fib_succ_sub_goldenConj_mul_fib a
    change _ = y at g
    nlinarith [congrArg (fun z : ℝ => z * a.fib) goldenRatio_add_goldenConj]
  have nz : y ≠ 0 := by linarith
  have nz' : 1-y⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hy).ne'
  have f : (a.fib:ℝ) ≠ 0 := by
    intro h
    rw [h,mul_zero] at diff
    linarith [inv_lt_one_of_one_lt₀ hy]
  refine ⟨(2*((a+1).fib:ℚ)-a.fib+2)/(2*a.fib),?_⟩
  push_cast
  rw [← sum,H,t,inv_pow]
  change √5 * (y⁻¹/(1-y⁻¹)) = _
  apply (eq_sub_iff_add_eq.mpr _)
  rw [eq_div_iff (by positivity : (2:ℝ)*a.fib ≠ 0)]
  calc
    _ = (√5 * (a.fib:ℝ)) * (2*(y⁻¹/(1-y⁻¹))+1) := by ring
    _ = _ := by
                rw [diff]
                have h : y-1 ≠ 0 := by linarith
                field_simp; ring
end
end I4Descenso.Fib
