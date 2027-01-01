import ArticleOne.I4ContactoPolynomialLoss
open ArticleI Real
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {φ : K →+* F} {L : IntermediateField ℚ K}
theorem denominatorFloor {η : ℝ} (ext : Extension φ L η) (kind : η = 0 ∨ η = 1)
    {Q : ℕ} (p : 0 < Q) {A : ℝ} (h : (Q:ℝ) ≤ exp A) : exp (-A) ≤ ‖φ (Q:K)‖ := by
  rw [map_natCast,exp_neg]
  have low := one_div_le_one_div_of_le (by positivity : (0:ℝ)<Q) h
  simp only [one_div] at low
  apply low.trans
  rcases kind with z|z
  · exact ext.integers z Q p
  have t := ext.arch z (Q:L)
  change ‖φ (L.val (Q:L))‖ = _ at t
  rw [map_natCast,map_natCast,map_natCast,Complex.norm_natCast] at t
  rw [t]
  have a : (1:ℝ) ≤ Q := by exact_mod_cast p
  exact (inv_le_one_of_one_le₀ a).trans a
