import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open Finset
open MvPowerSeries
variable {σ k : Type} [DecidableEq σ] [CommRing k]
def part {M : Type} [DecidableEq M] (χ : (σ →₀ ℕ) → M) (r : M)
    (F : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun a => if χ a = r then coeff a F else 0

theorem part_mul {M : Type} [DecidableEq M] [Monoid M]
    (χ : (σ →₀ ℕ) → M) (mult : ∀ a b, χ (a+b) = χ a * χ b)
    (r : M) (D F : MvPowerSeries σ k) (fixed : ∀ a, coeff a D ≠ 0 → χ a = 1) :
    D * part χ r F = part χ r (D*F) := by
  apply MvPowerSeries.ext
  intro a
  change _ = if χ a = r then coeff a (D*F) else 0
  rw [coeff_mul,coeff_mul]
  conv_rhs => rhs; rw [← Finset.sum_const_zero (s := Finset.HasAntidiagonal.antidiagonal a) (M := k)]
  rw [← Finset.sum_ite_irrel]
  apply sum_congr rfl
  intro x hx
  change coeff x.1 D * (if χ x.2 = r then coeff x.2 F else 0) = _
  by_cases h : coeff x.1 D = 0
  · simp [h]
  · have eq : χ a = χ x.2 := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx,mult,fixed _ h,one_mul]
    rw [eq]
    split <;> simp

open ArticleI
theorem residue {S : Alphabet} (m b : ℕ) (pow : ∀ i : S, (i.val : ZMod m)^b = 1)
    (r : ZMod m) (D F : MvPowerSeries S k)
    (fixed : ∀ a, coeff a D ≠ 0 → ∀ i, b ∣ a i) :
    D * part (fun a => (index S a : ZMod m)) r F =
      part (fun a => (index S a : ZMod m)) r (D * F) := by
  apply part_mul
  · intro a c
    simp [index,pow_add,Finset.prod_mul_distrib]
  · intro a ha
    simp only [index,Nat.cast_prod,Nat.cast_pow]
    apply Finset.prod_eq_one
    intro i _
    obtain ⟨j,hj⟩ := fixed a ha i
    rw [hj,pow_mul,pow,one_pow]
end I4Dispersa
