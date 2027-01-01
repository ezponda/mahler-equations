import ArticleOne.I4BaseEnergy
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset
open scoped Classical
def box (L : ℕ) := ((range (L+1)) ×ˢ (range (L+1))).erase (0,0)
def term (p : ℕ) (u : ℕ × ℕ) : ℝ := ((p:ℝ)⁻¹)^u.1 * ((p:ℝ)⁻¹)^u.2

theorem localCost {k p : ℕ} (h : Legal k p) (L : ℕ) :
    ∑ u ∈ box L, term p u ≤ weight p := by
  have a : (4:ℝ) ≤ p := by exact_mod_cast h.2.1
  have b : (0:ℝ) < p := by linarith
  let r := (p:ℝ)⁻¹
  have t : r < 1 := (inv_lt_one₀ b).mpr (by linarith)
  have e : ∑ i ∈ range (L+1), r^i ≤ (p:ℝ)/(p-1:ℝ) := by
    have d : 0 < (p:ℝ)-1 := by linarith
    have c := geom_sum_mul r (L+1)
    have v : 0 ≤ r^(L+1) := by unfold r; positivity
    rw [le_div_iff₀ d]
    have rp : r * p = 1 := inv_mul_cancel₀ b.ne'
    have g : (r-1)*p = 1-(p:ℝ) := by rw [sub_mul,rp,one_mul]
    have m := congrArg (· * (p:ℝ)) c
    rw [mul_assoc,g] at m
    nlinarith
  let R := range (L+1)
  have z := sum_erase_add (R ×ˢ R) (term p) (show (0,0) ∈ R ×ˢ R by simp [R])
  have eq : ∑ u ∈ R ×ˢ R, term p u = (∑ i ∈ R, r^i)^2 := by
    rw [sq,sum_mul_sum,sum_product]; rfl
  rw [eq,show term p (0,0) = 1 by simp [term]] at z
  have l : (∑ i ∈ R, r^i)^2 ≤ ((p:ℝ)/(p-1:ℝ))^2 := by
    have nr : 0 ≤ r := by unfold r; positivity
    gcongr
  have d : 0 < (p:ℝ)-2 := by linarith
  have c : 0 < (p:ℝ)-1 := by linarith
  have u : ((p:ℝ)/(p-1:ℝ))^2 ≤ weight p + 1 := by
    unfold weight
    field_simp
    nlinarith
  change ∑ u ∈ (R ×ˢ R).erase (0,0), term p u ≤ _
  linarith
end I4Base.Moduli
