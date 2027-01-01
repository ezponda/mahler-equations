import ArticleOne.I4ContactoConverge
open ArticleI Finset Real Polynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {φ : K →+* F} {α : K} {I : Type} {S : Alphabet}
    {f : I → Series} {y : I → F}

theorem absolutePolynomial (φ : K →+* F) (α : K) (P : Polynomial K) :
    Absolute φ (φ α) (P:Series) (φ (P.eval α)) := by
  have h : ∀ n ∉ P.support, placeTerm φ (φ α) (P:Series) n = 0 := by
    intro n hn
    simp [placeTerm,Polynomial.coeff_coe,Polynomial.notMem_support_iff.mp hn]
  constructor
  · rw [eval_eq_sum,sum_def,map_sum]
    simpa only [placeTerm,Polynomial.coeff_coe,map_mul,map_pow] using hasSum_sum_of_ne_finset_zero h
  exact (hasSum_sum_of_ne_finset_zero (s:=P.support)
    (f:=fun n => ‖placeTerm φ (φ α) (P:Series) n‖) (fun i hi => by rw [h i hi,norm_zero])).summable

variable [CompleteSpace F]
theorem cutValues (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    {L : IntermediateField ℚ K} {H M d : ℕ} {Z : ℝ} (pm : 0 < M)
    (q : Cleared L (sectionCut hs a H M) α H d Z) (i : I) :
    Absolute φ (φ α) (f i-sectionCut hs a H M i)
      (y i-φ ((q.P i).eval α / q.D.eval α)) := by
  have pw := pow_pos pm (Fintype.card S+2)
  obtain ⟨s,k,h⟩ := growthPrefixes hs (a i)
  have st := convergePlace φ lt (f:=sectionCut hs a H M i) ⟨s,k,h H _ pw⟩
  have b : Absolute φ (φ α) (sectionCut hs a H M i) _ := ⟨st.of_norm.hasSum,st⟩
  have prod := (absolutePolynomial φ α q.D).mul b
  rw [q.eq i] at prod
  have e := prod.1.unique (absolutePolynomial φ α (q.P i)).1
  have nz : φ (q.D.eval α) ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr q.regular
  have v := (eq_div_iff nz).mpr ((mul_comm _ _).trans e)
  constructor
  · rw [map_div₀,← v]
    apply ((vals i).sub b.1).congr_fun
    intro j
    simp [placeTerm,sub_mul]
  obtain ⟨u,l,g⟩ := growthTails (sol i) (a i)
  exact convergePlace φ lt ⟨u,l,g H _ pw⟩
