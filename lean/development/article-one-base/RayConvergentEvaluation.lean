import RayAnalyticProducts

/-! Evaluation is a ring homomorphism on the subring of series whose
term norms are summable at every point of the open unit disc. -/
namespace ArticleI.Manuscript

set_option autoImplicit false

private theorem rayTerm_add (f g : Series) (z : ℂ) (n : ℕ) :
    term (f+g) z n = term f z n + term g z n := by simp [term, add_mul]

private theorem rayTerm_neg (f : Series) (z : ℂ) (n : ℕ) :
    term (-f) z n = -term f z n := by simp [term]

def rayConvergentSeries : Subring Series where
  carrier := {f | Converges f}
  zero_mem' := by
    change Converges 0
    simpa only [Polynomial.coe_zero] using convPoly 0
  one_mem' := by
    change Converges 1
    simpa only [Polynomial.coe_one] using convPoly 1
  add_mem' {f g} hf hg := by
    change Converges f at hf
    change Converges g at hg
    intro z hz
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      rw [rayTerm_add]; exact norm_add_le _ _) ((hf z hz).add (hg z hz))
  mul_mem' hf hg := convMul hf hg
  neg_mem' {f} hf := by
    change Converges f at hf
    intro z hz
    simpa only [rayTerm_neg, norm_neg] using hf z hz

noncomputable def rayConvergentConstant : K →+* rayConvergentSeries :=
  PowerSeries.C.codRestrict rayConvergentSeries fun a => by
    change Converges (PowerSeries.C a)
    simpa only [Polynomial.coe_C] using convPoly (Polynomial.C a)

noncomputable def rayConvergentX : rayConvergentSeries :=
  ⟨PowerSeries.X, by
    change Converges PowerSeries.X
    simpa only [Polynomial.coe_X] using convPoly Polynomial.X⟩

noncomputable def rayEvaluateConvergent (z : ℂ) (inside : ‖z‖ < 1) : rayConvergentSeries →+* ℂ where
  toFun f := rayAnalyticSum f.val z
  map_zero' := by simp [rayAnalyticSum, term]
  map_one' := rayAnalyticSum_one z
  map_mul' f g := rayAnalyticSum_mul f.property g.property z inside
  map_add' f g := by
    have hf : Converges f.val := f.property
    have hg : Converges g.val := g.property
    change (∑' n, term (f.val + g.val) z n) = _
    simp_rw [rayTerm_add]
    exact ((hf z inside).of_norm.hasSum.add (hg z inside).of_norm.hasSum).tsum_eq

theorem rayEvaluateConvergent_C (z : ℂ) (inside : ‖z‖ < 1) (a : K) :
    rayEvaluateConvergent z inside (rayConvergentConstant a) = embed a := by
  have t (n : ℕ) : term (PowerSeries.C a) z n = if n = 0 then embed a else 0 := by
    by_cases h : n = 0 <;> simp [term, PowerSeries.coeff_C, h]
  change (∑' n, term (PowerSeries.C a) z n) = _
  simp_rw [t]
  simp

theorem rayEvaluateConvergent_X (z : ℂ) (inside : ‖z‖ < 1) :
    rayEvaluateConvergent z inside rayConvergentX = z := rayAnalyticSum_X z

end ArticleI.Manuscript
