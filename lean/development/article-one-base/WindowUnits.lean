import WindowSmooth
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The compatible unit classes for the reciprocal window multipliers. -/
namespace ArticleI.Manuscript
open Finset

/-- The extra primes at which one must impose residue one. -/
def extraPrimeProduct (S : Finset ℕ) (f : ℕ) : ℕ :=
  ∏ p ∈ S with ¬ p ∣ f, p

/-- A fixed modulus works for all unit classes of the conductor. The
outside primes are handled by the Chinese remainder theorem in one step. -/
theorem conductorProgression (S : Finset ℕ) (f a : ℕ)
    (prime : ∀ p ∈ S, p.Prime) (unit : a.Coprime f) :
    ∃ r : ℕ, ∀ u, u ≡ r [MOD f * extraPrimeProduct S f] →
      u ≡ a [MOD f] ∧ ∀ p ∈ S, ¬ p ∣ u := by
  let G := extraPrimeProduct S f
  have cop : f.Coprime G := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hp,nd⟩ := mem_filter.mp hp
    exact ((prime p hp).coprime_iff_not_dvd.mpr nd).symm
  let r := Nat.chineseRemainder cop a 1
  refine ⟨r.val,fun u hu => ?_⟩
  have left : u ≡ a [MOD f] := (hu.of_dvd (dvd_mul_right f G)).trans r.property.1
  refine ⟨left,fun p hp dv => ?_⟩
  by_cases pf : p ∣ f
  · have eq := (left.of_dvd pf).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)
    have pa := Nat.modEq_zero_iff_dvd.mp eq
    exact (prime p hp).not_dvd_one
      (show p ∣ 1 by rw [← unit.gcd_eq_one]; exact Nat.dvd_gcd pa pf)
  · have dg : p ∣ G := dvd_prod_of_mem _ (mem_filter.mpr ⟨hp,pf⟩)
    have right := ((hu.of_dvd (dvd_mul_left G f)).trans r.property.2).of_dvd dg
    have eq := right.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)
    exact (prime p hp).not_dvd_one (Nat.modEq_zero_iff_dvd.mp eq)

/-- Simultaneous samples in the prescribed unit classes, avoiding both
families of excluded shifts and dilations. The width hypothesis isolates
the quantitative comparison that must be checked at the common scale. -/
theorem selectConductorProgressions {ι : Type} (Q B R f n d K : ℕ)
    (hQ : 0 < Q) (hR : 0 < R) (hf : 0 < f)
    (H : Fin n → ℕ) (S T : Finset ℕ) (prime : ∀ p ∈ S, p.Prime)
    (lo hi a : ι → ℕ) (unit : ∀ j, (a j).Coprime f)
    (support : ∀ s ∈ T, s.primeFactors ⊆ S)
    (bounds : ∀ s ∈ T, 0 < s ∧ s < 2^K)
    (wide : ∀ j, lo j + (f*extraPrimeProduct S f)*
      (((d+1)^n * K^S.card)*(B+((hi j-lo j)/R+1))+3) ≤ hi j) :
    ∃ u : ι → ℕ, ∀ j, u j ∈ Icc (lo j) (hi j) ∧ u j ≡ a j [MOD f] ∧
      (∀ p ∈ S, ¬ p ∣ u j) ∧
      ∀ e : Fin n → ℕ, (∀ i, e i ≤ d) → ∀ s ∈ T,
        (∀ t ∈ Icc 1 B, u j*Q ≠ (∑ i, e i*H i)+t*s) ∧
        (R ≤ s/s.gcd Q → ¬ u j*Q ≡ (∑ i, e i*H i) [MOD s]) := by
  choose r hr using fun j => conductorProgression S f (a j) prime (unit j)
  have nonzero : 0 < f*extraPrimeProduct S f := mul_pos hf
    (prod_pos fun p hp => (prime p (mem_filter.mp hp).1).pos)
  obtain ⟨u,hu⟩ := selectSmoothProgressions Q B R _ n d K hQ hR nonzero
    H S T lo hi r support bounds wide
  refine ⟨u,fun j => ⟨(hu j).1,?_,?_,(hu j).2.2⟩⟩
  · exact (hr j _ (hu j).2.1).1
  · exact (hr j _ (hu j).2.1).2

/-- Sufficient inequalities for the width budget. In the application,
the three comparisons are the small-seed cost, the congruence spacing,
and the fixed endpoint and progression costs. -/
theorem roomForSieve (m C B R lo hi : ℕ) (interval : lo ≤ hi)
    (seedBudget : m*C*B ≤ (hi-lo)/3)
    (modulusBudget : 3*(m*C) ≤ R)
    (roundingBudget : m*(C+3) ≤ (hi-lo)/3) :
    lo + m*(C*(B+((hi-lo)/R+1))+3) ≤ hi := by
  let W := hi-lo
  have x : (m*C)*(W/R) ≤ W/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    calc
      ((m*C)*(W/R))*3 = (3*(m*C))*(W/R) := by ac_rfl
      _ ≤ R*(W/R) := Nat.mul_le_mul_right _ modulusBudget
      _ ≤ W := Nat.mul_div_le _ _
  have split : m*(C*(B+(W/R+1))+3) = m*C*B + (m*C)*(W/R) + m*(C+3) := by
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    ac_rfl
  change lo + m*(C*(B+(W/R+1))+3) ≤ hi
  rw [split]
  have pay := Nat.div_mul_le_self W 3
  have exactWidth : lo + W = hi := Nat.add_sub_of_le interval
  omega

end ArticleI.Manuscript
