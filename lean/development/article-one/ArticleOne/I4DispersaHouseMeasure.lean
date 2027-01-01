import ArticleOne.I4DispersaDenominators
import Mathlib.Algebra.Algebra.Hom.Rat

noncomputable section
namespace I4Dispersa.Printed
open NumberField MvPolynomial Finset Real Filter
open scoped NumberField Classical NNReal

variable {K J : Type} [Field K] [NumberField K]

abbrev IntegerEmbedding (K : Type) [Field K] :=
  {σ : 𝓞 K →+* ℂ // Function.Injective σ}

def restrictEmbedding (σ : K →ₐ[ℚ] ℂ) : IntegerEmbedding K :=
  ⟨σ.toRingHom.comp (algebraMap (𝓞 K) K), σ.injective.comp RingOfIntegers.coe_injective⟩

/-- Every embedding of the ring of integers extends uniquely to its fraction field. -/
def integerEmbeddings (K : Type) [Field K] [NumberField K] :
    (K →ₐ[ℚ] ℂ) ≃ IntegerEmbedding K where
  toFun := restrictEmbedding
  invFun σ := (IsFractionRing.lift (K := K) σ.property).toRatAlgHom
  left_inv σ := by
    have e : IsFractionRing.lift (K := K) (restrictEmbedding σ).property = σ.toRingHom :=
      IsFractionRing.lift_unique _ (fun _ => rfl)
    exact AlgHom.ext (fun x => RingHom.congr_fun e x)
  right_inv σ := by
    apply Subtype.ext
    apply RingHom.ext
    intro x
    change IsFractionRing.lift (K := K) σ.property (algebraMap (𝓞 K) K x) = σ.val x
    exact IsLocalization.lift_eq _ x

instance (K : Type) [Field K] [NumberField K] : Fintype (IntegerEmbedding K) :=
  Fintype.ofEquiv _ (integerEmbeddings K)

/-- The largest modulus of a coefficient under the complex embeddings of the ring of integers.
The value for the zero polynomial is zero. -/
def coefficientHouse (P : MvPolynomial J (𝓞 K)) : ℝ :=
  (((P.support ×ˢ (univ : Finset (IntegerEmbedding K))).sup
    (fun z => ‖z.2.val (P.coeff z.1)‖₊) : ℝ≥0) : ℝ)

theorem coefficientHouse_le_iff (P : MvPolynomial J (𝓞 K)) {b : ℝ} (bp : 0 ≤ b) :
    coefficientHouse P ≤ b ↔
      ∀ i ∈ P.support, ∀ σ : IntegerEmbedding K, ‖σ.val (P.coeff i)‖ ≤ b := by
  unfold coefficientHouse
  rw [← Real.le_toNNReal_iff_coe_le bp, Finset.sup_le_iff]
  constructor
  · intro h i hi σ
    exact (Real.le_toNNReal_iff_coe_le bp).mp (h (i,σ) (mem_product.mpr ⟨hi,mem_univ σ⟩))
  · rintro h ⟨i,σ⟩ hi
    exact (Real.le_toNNReal_iff_coe_le bp).mpr (h i (mem_product.mp hi).1 σ)

theorem integerHeight_eq_log_house (P : MvPolynomial J (𝓞 K)) :
    integerHeight P = log (max 1 (coefficientHouse P)) := by
  let values := insert (1:ℝ) ((P.support ×ˢ (univ : Finset (K →ₐ[ℚ] ℂ))).image
    (fun z => ‖z.2 (P.coeff z.1 : K)‖))
  let top := values.sup' (insert_nonempty _ _) id
  have one : 1 ≤ top := le_sup' id (mem_insert_self _ _)
  have bound : coefficientHouse P ≤ top := by
    apply (coefficientHouse_le_iff P (zero_le_one.trans one)).mpr
    intro i hi σ
    obtain ⟨τ,rfl⟩ := (integerEmbeddings K).surjective σ
    apply le_sup' id
    exact mem_insert_of_mem (mem_image.mpr ⟨(i,τ),mem_product.mpr ⟨hi,mem_univ τ⟩,rfl⟩)
  change log top = _
  congr 1
  apply le_antisymm _ (max_le one bound)
  apply Finset.sup'_le
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · exact le_max_left _ _
  · obtain ⟨⟨i,τ⟩,hi,rfl⟩ := mem_image.mp ht
    have nonneg : 0 ≤ coefficientHouse P := by unfold coefficientHouse; positivity
    apply le_trans _ (le_max_right _ _)
    exact (coefficientHouse_le_iff P nonneg).mp le_rfl i (mem_product.mp hi).1
      (restrictEmbedding τ)

theorem coefficientHouse_attained {P : MvPolynomial J (𝓞 K)} (nz : P ≠ 0) :
    ∃ i ∈ P.support, ∃ σ : IntegerEmbedding K, coefficientHouse P = ‖σ.val (P.coeff i)‖ := by
  obtain ⟨i,hi⟩ := support_nonempty.mpr nz
  obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let s := P.support ×ˢ (univ : Finset (IntegerEmbedding K))
  let value (z : (J →₀ ℕ) × IntegerEmbedding K) := ‖z.2.val (P.coeff z.1)‖
  obtain ⟨⟨j,σ⟩,hj,b⟩ := exists_max_image s value
    ⟨(i,restrictEmbedding τ.toRatAlgHom),mem_product.mpr ⟨hi,mem_univ _⟩⟩
  have hn : 0 ≤ value (j,σ) := norm_nonneg _
  have houseNonneg : 0 ≤ coefficientHouse P := by unfold coefficientHouse; positivity
  refine ⟨j,(mem_product.mp hj).1,σ,le_antisymm ?_ ?_⟩
  · exact (coefficientHouse_le_iff P hn).mpr (fun i hi ρ => b (i,ρ)
      (mem_product.mpr ⟨hi,mem_univ ρ⟩))
  · exact (coefficientHouse_le_iff P houseNonneg).mp le_rfl j (mem_product.mp hj).1 σ

/-- The nonvanishing assertion has no height or degree threshold. The quantitative
assertion has one threshold for each degree bound and includes degree zero. -/
def MeasureConclusion (τ : K →+* ℂ) (ξ : J → ℂ) :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    (∀ P : MvPolynomial J (𝓞 K), P ≠ 0 →
      0 < ‖eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ P‖) ∧
    ∀ u : ℕ, ∃ h₀ : ℝ, ∀ P : MvPolynomial J (𝓞 K), P ≠ 0 → P.totalDegree ≤ u →
      let h := log (max 1 (coefficientHouse P))
      h₀ ≤ h → -(C*h*exp (C*(log h)^(1-δ))) ≤
        log ‖eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ P‖

theorem measureForHouse (τ : K →+* ℂ) (ξ : J → ℂ) {C δ : ℝ}
    (cp : 0 < C) (dp : 0 < δ)
    (nonzero : ∀ F : MvPolynomial J K, F ≠ 0 → eval₂Hom τ ξ F ≠ 0)
    (bound : ∀ u : ℕ, ∀ᶠ h : ℝ in atTop, ∀ F : MvPolynomial J K, F ≠ 0 →
      F.totalDegree ≤ u → (∀ i ∈ F.support, CoeffBound (F.coeff i) h) →
      -(C*h*exp (C*(log h)^(1-δ))) ≤ log ‖eval₂Hom τ ξ F‖) :
    MeasureConclusion τ ξ := by
  refine ⟨C,δ,cp,dp,?_,?_⟩
  · intro P pn
    have mapped : MvPolynomial.map (algebraMap (𝓞 K) K) P ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ RingOfIntegers.coe_injective)).mpr pn
    rw [norm_pos_iff, ← eval₂Hom_map_hom]
    exact nonzero _ mapped
  · intro u
    obtain ⟨h₀, estimate⟩ := integerMeasure τ ξ C δ nonzero bound u
    refine ⟨h₀,?_⟩
    intro P pn deg h hh
    have hh' : h₀ ≤ integerHeight P := by rw [integerHeight_eq_log_house]; exact hh
    have b := (nonzero_and_log (estimate P pn deg hh')).2
    simpa only [integerHeight_eq_log_house] using b

theorem emptyMeasureForHouse [IsEmpty J] (τ : K →+* ℂ) (ξ : J → ℂ) :
    MeasureConclusion τ ξ := by
  obtain ⟨C,δ,cp,dp,estimate⟩ := emptyMeasure τ ξ
  refine ⟨C,δ,cp,dp,?_,?_⟩
  · intro P pn
    exact (exp_pos _).trans_le (estimate P pn)
  · intro u
    refine ⟨0,?_⟩
    intro P pn _ h _
    have b := (nonzero_and_log (estimate P pn)).2
    simpa only [integerHeight_eq_log_house] using b

end I4Dispersa.Printed
