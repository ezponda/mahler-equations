import ArticleOne.I4DispersaCartier
noncomputable section
namespace I4Dispersa
open Finset
open MvPowerSeries
variable {σ k : Type} [DecidableEq σ] [Field k]
def Cap (i : σ) (F : MvPowerSeries σ k) (b : ℕ) :=
  ∀ a, coeff a F ≠ 0 → a i ≤ b

theorem capMul {i : σ} {D F : MvPowerSeries σ k} {a b : ℕ} (d : Cap i D a) (f : Cap i F b) :
    Cap i (D*F) (a+b) := by
  intro t ht
  rw [coeff_mul] at ht
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero ht
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, Finsupp.add_apply]
  exact Nat.add_le_add (d _ (left_ne_zero_of_mul h)) (f _ (right_ne_zero_of_mul h))

theorem capPow {i : σ} {D : MvPowerSeries σ k} {b : ℕ} (d : Cap i D b) (n : ℕ) :
    Cap i (D^n) (n*b) := by
  induction n with
  | zero =>
    intro t ht
    by_cases h : t = 0
    · simp [h]
    · simp [coeff_one,h] at ht
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact capMul ih d

theorem exception (p : ℕ) [ExpChar k p] (hp : p ≠ 0) (n : ℕ)
    (r : σ →₀ ℕ) (hr : ∀ i, r i < p^n) (D G : MvPolynomial σ k)
    (F : MvPowerSeries σ k) (hd : D ≠ 0) (hg : G ≠ 0)
    (eq : slice F (p^n) r = G) {b : ℕ} (hb : b < p^n)
    (num : Box ((D : MvPowerSeries σ k)*F) b) (i : σ) :
    MvPolynomial.degreeOf i G = 0 ∧ r i ≤ b := by
  let φ := iterateFrobenius k p n
  let E := MvPolynomial.map φ D
  have em : (E : MvPowerSeries σ k) = MvPowerSeries.map φ (D : MvPowerSeries σ k) := by
    ext a
    simp [E, MvPolynomial.coeff_coe, MvPolynomial.coeff_map, coeff_map]
  have en : E ≠ 0 := by
    intro h
    apply hd
    ext a
    have hh := congrArg (fun T : MvPolynomial σ k => T.coeff a) h
    simpa [E,MvPolynomial.coeff_map] using hh
  have de : MvPolynomial.degreeOf i D ≤ MvPolynomial.degreeOf i E := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro a ha
    apply MvPolynomial.monomial_le_degreeOf
    simpa [E,MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using ha
  have d : Cap i (D : MvPowerSeries σ k) (MvPolynomial.degreeOf i D) := by
    intro a ha
    rw [MvPolynomial.coeff_coe] at ha
    exact MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr ha)
  have bd := capMul (show Cap i ((D : MvPowerSeries σ k)*F) b from fun a h => num a h i)
    (capPow d (p^n-1))
  have top : ∃ a ∈ (E*G).support, MvPolynomial.degreeOf i (E*G) ≤ a i := by
    by_contra! h
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show (E*G).support ≠ ∅ by simp [en,hg])
    have pos := Nat.zero_lt_of_lt (h a ha)
    have le : MvPolynomial.degreeOf i (E*G) ≤ MvPolynomial.degreeOf i (E*G)-1 :=
      MvPolynomial.degreeOf_le_iff.mpr fun t ht => Nat.le_sub_one_of_lt (h t ht)
    omega
  obtain ⟨a,ha,le⟩ := top
  rw [MvPolynomial.degreeOf_mul_eq (n := i) en hg] at le
  have nz : coeff a ((E*G : MvPolynomial σ k) : MvPowerSeries σ k) ≠ 0 := by
    rw [MvPolynomial.coeff_coe]
    exact MvPolynomial.mem_support_iff.mp ha
  rw [MvPolynomial.coe_mul, em, ← eq, frobSlice p hp n r hr] at nz
  have h := bd (r + p^n • a) nz
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.sub_mul, one_mul] at h
  have aux := Nat.mul_le_mul_right (MvPolynomial.degreeOf i D) (show 1 ≤ p^n by omega)
  rw [one_mul] at aux
  have z := Nat.mul_le_mul_left (p^n) (Nat.le_trans (Nat.add_le_add_right de _) le)
  rw [Nat.mul_add] at z
  have small : p^n * MvPolynomial.degreeOf i G < p^n := by omega
  exact ⟨Nat.eq_zero_of_le_zero (by nlinarith),by omega⟩
end I4Dispersa
