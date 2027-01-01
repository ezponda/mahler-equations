import ArticleOne.I4DispersaRatio
noncomputable section
namespace I4Dispersa
open Finset
open MvPowerSeries
variable {σ k : Type} [DecidableEq σ] [Fintype σ] [Field k]

def size (a : σ →₀ ℕ) := ∑ i, a i

theorem polySize (P : MvPolynomial σ k) {a : σ →₀ ℕ}
    (h : P.coeff a ≠ 0) : size a ≤ P.totalDegree := by
  have he := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_fintype _ _ (by simp)] at he
  exact he

theorem rows (D N : MvPolynomial σ k) (F : MvPowerSeries σ k) (hd : D ≠ 0)
    (eq : (D : MvPowerSeries σ k)*F = N) {b : ℕ}
    (d : D.totalDegree ≤ b) (n : N.totalDegree ≤ b) :
    (∃ G : MvPolynomial σ k, F = G) ↔
      ∀ a, b < size a → size a ≤ 2*b → coeff a F = 0 := by
  constructor
  · rintro ⟨G,rfl⟩ a ha _
    rw [MvPolynomial.coeff_coe]
    by_contra nz
    have hg : G ≠ 0 := by intro h; simp [h] at nz
    rw [← MvPolynomial.coe_mul,MvPolynomial.coe_inj] at eq
    rw [← eq, MvPolynomial.totalDegree_mul_of_isDomain hd hg] at n
    have := polySize G nz
    omega
  · intro test
    let w : (σ →₀ ℕ) → ℝ := fun a => size a
    have bd (P : MvPolynomial σ k) (h : P.totalDegree ≤ b) :
        Bounded w b (P : MvPowerSeries σ k) := by
      intro a ha
      rw [MvPolynomial.coeff_coe]
      by_contra nz
      apply ha.not_ge
      change (size a : ℝ) ≤ b
      exact_mod_cast (polySize P nz).trans h
    have cut : Bounded w b F := by
      by_contra inf
      have wa (a c) : w (a+c) = w a + w c := by simp [w,size,sum_add_distrib]
      have wn (a) : 0 ≤ w a := Nat.cast_nonneg _
      obtain ⟨a,lo,hi,h⟩ := interval w wa wn D F
        (MvPolynomial.coe_eq_zero_iff.not.mpr hd) (Nat.cast_nonneg b)
        (bd D d) (eq.symm ▸ bd N n) inf
      apply h
      apply test
      · exact_mod_cast (show (b : ℝ) < size a from lo)
      · rw [two_mul]
        exact_mod_cast (show (size a : ℝ) ≤ b + (b : ℝ) from hi)
    apply polyOfBound (fun _ => 2) (fun _ => by decide) F (x := b * Real.log 2)
    intro a ha
    apply cut
    have he : weight (fun _ : σ => 2) a = (size a : ℝ)*Real.log 2 := by
      simp [weight,size,Finset.sum_mul]
    rw [he] at ha
    exact lt_of_mul_lt_mul_right ha (Real.log_nonneg (by norm_num))
end I4Dispersa
