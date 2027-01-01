import WindowUnits
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! A common asymptotic scale for the finite multiplier exclusions. -/
namespace ArticleI.Manuscript
open Filter
open scoped Topology

private theorem eventuallyPolyLeExp (c d r : ℕ) (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, c*(n+1)^d ≤ r^n := by
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have rat : Tendsto (fun n : ℕ => ((c*2^d : ℕ) : ℝ) * ((n:ℝ)^d/(r:ℝ)^n))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt d hr').const_mul
      ((c*2^d : ℕ) : ℝ)
  filter_upwards [rat.eventually_lt_const (show (0:ℝ) < 1 from zero_lt_one),
    eventually_ge_atTop (1:ℕ)] with n small hn
  have pos : 0 < (r:ℝ)^n := pow_pos (by linarith) _
  rw [← mul_div_assoc, div_lt_iff₀ pos, one_mul] at small
  have cut : (c*2^d)*n^d < r^n := by exact_mod_cast small
  calc
    c*(n+1)^d ≤ c*(2*n)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (c*2^d)*n^d := by rw [mul_pow,mul_assoc]
    _ ≤ r^n := cut.le

/-- Two exponential growth rates suffice. A fixed finite family of
relative subintervals can use one width constant and one threshold.
The bound holds for every interval meeting the relative-width condition. -/
theorem eventualSieveWidth (m c C d r s : ℕ) (hc : 0 < c) (hr : 1 < r) (hs : 1 < s) :
    ∀ᶠ n : ℕ in atTop, ∀ lo hi : ℕ, lo ≤ hi → (r^n)^2 ≤ c*(hi-lo) →
      lo + m*((C*(n+1)^d)*(r^n+((hi-lo)/s^n+1))+3) ≤ hi := by
  filter_upwards [eventuallyPolyLeExp (c*3*m*(C+3)) d r hr,
    eventuallyPolyLeExp (3*m*C) d s hs] with n cost size
  intro lo hi hlo width
  let W := hi-lo
  let J := (n+1)^d
  have Jpos : 1 ≤ J := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have pay : c*(3*(m*(C*J+3))) ≤ r^n := by
    have le : C*J+3 ≤ (C+3)*J := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 3 Jpos) _
    calc
      c*(3*(m*(C*J+3))) ≤ c*(3*(m*((C+3)*J))) :=
        Nat.mul_le_mul_left c (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left m le))
      _ = (c*3*m*(C+3))*J := by ring
      _ ≤ r^n := cost
  have seed : m*(C*J)*r^n ≤ W/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    apply Nat.le_of_mul_le_mul_left (c := c) _ hc
    have x : c*(3*(m*(C*J))) ≤ r^n := by
      apply le_trans _ pay
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    calc
      c*(m*(C*J)*r^n*3) = (c*(3*(m*(C*J))))*r^n := by ring
      _ ≤ r^n*r^n := Nat.mul_le_mul_right _ x
      _ = (r^n)^2 := by rw [pow_two]
      _ ≤ c*W := width
  have round : m*(C*J+3) ≤ W/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    apply Nat.le_of_mul_le_mul_left (c := c) _ hc
    calc
      c*(m*(C*J+3)*3) = c*(3*(m*(C*J+3))) := by ring
      _ ≤ r^n := pay
      _ ≤ r^n*r^n := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      _ = (r^n)^2 := by rw [pow_two]
      _ ≤ c*W := width
  exact roomForSieve m (C*J) (r^n) (s^n) lo hi hlo seed
    (by simpa [Nat.mul_assoc] using size) round

open Finset in
/-- The arithmetic sample sieve works at every sufficiently large
geometric scale. The choices of candidate target and box sizes at that
scale are uniform within the stated bounds. -/
theorem geometricWindowSamples {ι : Type} (S : Finset ℕ) (f n d k c r s : ℕ)
    (prime : ∀ p ∈ S, p.Prime) (hf : 0 < f) (hc : 0 < c) (hr : 1 < r) (hs : 1 < s) :
    ∀ᶠ h : ℕ in atTop, ∀ (Q : ℕ), 0 < Q → ∀ (H : Fin n → ℕ) (T : Finset ℕ),
      (∀ a ∈ T, a.primeFactors ⊆ S) →
      (∀ a ∈ T, 0 < a ∧ a < 2^(k*(h+1))) →
      ∀ (lo hi a : ι → ℕ), (∀ j, (a j).Coprime f) →
      (∀ j, lo j ≤ hi j ∧ (r^h)^2 ≤ c*(hi j-lo j)) →
      ∃ u : ι → ℕ, ∀ j, u j ∈ Icc (lo j) (hi j) ∧ u j ≡ a j [MOD f] ∧
        (∀ p ∈ S, ¬ p ∣ u j) ∧
        ∀ e : Fin n → ℕ, (∀ i, e i ≤ d) → ∀ t ∈ T,
          (∀ v ∈ Icc 1 (r^h), u j*Q ≠ (∑ i, e i*H i)+v*t) ∧
          (s^h ≤ t/t.gcd Q → ¬ u j*Q ≡ (∑ i, e i*H i) [MOD t]) := by
  let m := f*extraPrimeProduct S f
  let C := (d+1)^n*k^S.card
  filter_upwards [eventualSieveWidth m c C S.card r s hc hr hs] with h legal
  intro Q hQ H T support bound lo hi a unit size
  have pos : 0 < s^h := pow_pos (by omega) _
  apply selectConductorProgressions Q (r^h) (s^h) f n d (k*(h+1))
    hQ pos hf H S T prime lo hi a unit support bound
  intro j
  have compare := legal (lo j) (hi j) (size j).1 (size j).2
  simpa only [m,C,mul_pow,mul_assoc] using compare

end ArticleI.Manuscript
