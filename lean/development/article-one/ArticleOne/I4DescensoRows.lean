import ArticleOne.I4DescensoClassification
import Mathlib.Analysis.Complex.Basic
namespace I4Descenso.Fib
open Real Polynomial
open scoped Classical
noncomputable section

def mono (S : Finset ℕ) := Submonoid.closure (S : Set ℕ)

theorem supported (S : Finset ℕ) (T : Set ℕ) (h : ∀ n ∈ T, n ∈ mono S) :
    ∀ n, (o T n ≠ 0 ∨ weight T n ≠ 0) → n ∈ mono (insert 2 S) := by
  have inc : mono S ≤ mono (insert 2 S) :=
    Submonoid.closure_mono (fun _ hx => Finset.mem_insert_of_mem hx)
  have hc (n : ℕ) (hn : c T n ≠ 0) : n ∈ mono (insert 2 S) := by
    unfold c at hn
    split at hn
    · next a => exact inc (h n a.1)
    · contradiction
  intro n hn
  rcases hn with a|a
  · unfold o at a
    split at a
    · next b => exact inc (h n b.1)
    · contradiction
  by_cases z : c T n = 0
  · rw [weight,z,shifted] at a
    split at a
    · next e =>
      have ne : c T (n/2) ≠ 0 := by intro u; simp [u] at a
      have two : 2 ∈ mono (insert 2 S) := Submonoid.subset_closure (Finset.mem_insert_self _ _)
      have m := (mono (insert 2 S)).mul_mem two (hc _ ne)
      rwa [Nat.mul_div_cancel' (even_iff_two_dvd.mp e)] at m
    · simp at a
  exact hc n z

theorem bounded (T : Set ℕ) (n : ℕ) : |o T n| ≤ 1 ∧ |weight T n| ≤ 1 := by
  unfold o weight shifted c
  split_ifs <;> norm_num

def Mark (x : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ IsIntegral ℤ x⁻¹ ∧
    ∀ (A : Subalgebra ℚ ℝ) (b : A), (b:ℝ) = x⁻¹ →
      ∀ σ : A →ₐ[ℚ] ℂ, σ b ≠ (x⁻¹:ℝ) → ‖σ b‖ ≤ 1

theorem marked : Mark t := by
  refine ⟨tp,tl,?_,?_⟩
  · rw [t,inv_inv]
    refine ⟨X^2-(X+1),monic_X_pow_sub ?_,?_⟩
    · exact lt_of_le_of_lt (degree_add_le _ _) (by simp)
    · simp [goldenRatio_sq]
  intro A b hb σ ne
  rw [t,inv_inv] at hb ne
  have id : b^2 = b+1 := by
    apply Subtype.ext
    change (b:ℝ)^2 = (b:ℝ)+1
    rw [hb,goldenRatio_sq]
  have z := congrArg σ id
  simp only [map_pow,map_add,map_one] at z
  have g : (goldenRatio:ℂ)^2 = goldenRatio+1 := by exact_mod_cast goldenRatio_sq
  have prod : (σ b - goldenRatio)*(σ b + goldenRatio - 1) = 0 := by
    linear_combination z - g
  have e : σ b = (goldenConj:ℂ) := by
    have hh := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne)
    rw [← one_sub_goldenConj]
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination hh
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_neg goldenConj_neg]
  linarith [neg_one_lt_goldenConj]

/-- The outstanding restricted case of scalarcells. The two seeds are
the character modulo four and the Lambert seed of conductor one. -/
def TwoSeedScalar : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → 2 ∈ P →
    ∀ x : ℝ, Mark x → ∀ u v : ℕ → ℤ,
      (∀ n, (u n ≠ 0 ∨ v n ≠ 0) → n ∈ mono P) →
      (∀ n, |u n| ≤ 1 ∧ |v n| ≤ 1) →
      ((Function.support u).Infinite ∨ (Function.support v).Infinite) →
      Transcendental ℚ ((∑' n, (u n:ℝ)*(x^n/(1+(x^n)^2))) +
        ∑' n, (v n:ℝ)*(x^n/(1-x^n)))

theorem fibonaccisub (input : TwoSeedScalar) (S : Finset ℕ)
    (primes : ∀ p ∈ S, Nat.Prime p) (T : Set ℕ) (h : ∀ n ∈ T, n ∈ mono S) :
    IsAlgebraic ℚ (∑' n, term T n) ↔ Rays T := by
  apply classification
  apply input (insert 2 S) _ (Finset.mem_insert_self _ _) t marked
    (o T) (weight T) (supported S T h) (bounded T)
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl|hs
  · exact Nat.prime_two
  · exact primes p hs

theorem shiftedValue (T : Set ℕ) (h : Rays T) :
    (infiniteRows T).Finite ∧ ∃ q : ℚ, HasSum (term T)
      (q - ((infiniteRows T).ncard:ℝ) * √5 / 2) :=
  value T ((rays T).mpr h)

end
end I4Descenso.Fib
