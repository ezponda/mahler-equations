import Core.Transfer
noncomputable section
namespace II108
open MvPolynomial
open scoped NumberField Classical
variable {E K J : Type} [Field E] [NumberField E] [Field K]
theorem clean (ι : E →+* K) (P : MvPolynomial J K) (hn : P ≠ 0) (B : ℝ)
    (a : K) (ha : a ≠ 0)
    (h : ∀ m, ∃ x : 𝓞 E, ι (x:E) = a * P.coeff m ∧ ∀ τ : E →+* ℂ, ‖τ (x:E)‖ ≤ B) :
    ∃ W : MvPolynomial J (𝓞 E), W ≠ 0 ∧ W.totalDegree = P.totalDegree ∧
      (∀ m, ∀ τ : E →+* ℂ, ‖τ (W.coeff m : E)‖ ≤ B) ∧
      MvPolynomial.map (ι.comp (algebraMap (𝓞 E) E)) W = C a * P := by
  choose x hx hb using h
  let W := ∑ m ∈ P.support, monomial m (x m)
  have xc (m) : W.coeff m = x m := by
    simp only [W,coeff_sum,coeff_monomial]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · next no =>
      have hz := hx m
      rw [notMem_support_iff.mp no,mul_zero] at hz
      exact (Subtype.ext (ι.injective (hz.trans (map_zero ι).symm))).symm
  have sp : W.support = P.support := by
    ext m
    rw [mem_support_iff,mem_support_iff,xc]
    constructor
    · intro he hz
      have hh := hx m
      rw [hz,mul_zero] at hh
      exact he (Subtype.ext (ι.injective (hh.trans (map_zero ι).symm)))
    · intro he hz
      exact mul_ne_zero ha he ((hx m).symm.trans (by simp [hz]))
  refine ⟨W,?_,by rw [totalDegree,sp]; rfl,fun m τ => by rw [xc];exact hb m τ,?_⟩
  · intro he
    rw [he,support_zero] at sp
    exact hn (by simpa using sp.symm)
  · ext m
    rw [coeff_map,xc,coeff_C_mul]
    exact hx m
