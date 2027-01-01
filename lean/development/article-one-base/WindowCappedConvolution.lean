import WindowInteriorAssignment
import WindowOuterLabels

/-! Exact deletion of high subtotals for a fixed choice of outer labels. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

/-- After grouping interior seeds, the factors of the retained Taylor
convolution are either box polynomials or the exterior seeds. -/
def windowFibreFactor {ι π : Type} (Q : π → Polynomial K) (f : ι → Series) :
    π ⊕ ι → Series :=
  Sum.elim (fun a => (Q a : Series)) f

/-- The box cap applies only to actual box indices. Its value for an
exterior factor is immaterial. -/
def windowCapCondition {ι π : Type} (positions : Finset π) (H : π → ℕ)
    (P : π → Polynomial ℤ) (l : (π ⊕ ι) →₀ ℕ) : Prop :=
  ∀ a ∈ positions, l (.inl a) ≤ H a * (P a).natDegree

/-- For one fixed tuple of dilation and seed labels, choose the
interior grouping once and then read every coefficient. Exterior
seed indices remain independent. The cap deletes complete fibres
before any term is tested for arithmetic isolation. -/
theorem windowCappedConvolution {ι π : Type} (I : Finset ι) (positions small : Finset π)
    (H : π → ℕ) (hH : ∀ j ∈ positions, 0 < H j)
    (label : ι → IntegralSeedLabel) (dilate : ι → ℕ) (scalar : ι → K)
    (D k₀ : ℕ) (count : I.card ≤ D) (orders : ∀ i ∈ I, (label i).order ≤ k₀)
    (positive : ∀ i ∈ I, 0 < dilate i) (P : π → Polynomial ℤ) (W : π → Polynomial K)
    (fact : ∀ j ∈ positions, (boxPolynomial (P j) (H j) : Series) =
      (1-PowerSeries.X^(H j))^(D*(k₀+1)) * (W j : Series))
    (deg : ∀ j ∈ positions, D*(k₀+1)*H j+(W j).natDegree = H j*(P j).natDegree) :
    let f := fun i => V (dilate i) (label i).series
    ∃ (inside : Finset ι) (cover : inside → π) (Q : π → Polynomial K),
      (∀ i, i ∈ inside ↔ i ∈ I ∧ label i ≠ .impulse ∧
        ∃ j ∈ positions, (label i).conductor*dilate i ∣ H j) ∧
      (∀ i, cover i ∈ positions ∧
        (label i.val).conductor*dilate i.val ∣ H (cover i)) ∧
      (∀ i : inside, (∃ j ∈ positions ∩ small,
        (label i.val).conductor * dilate i.val ∣ H j) → cover i ∈ small) ∧
      (∀ i : inside, ∀ j ∈ positions ∩ small,
        (label i.val).conductor * dilate i.val ∣ H j → H (cover i) ≤ H j) ∧
      (∀ a ∈ positions, (Q a : Series) =
        (boxPolynomial (P a) (H a) : Series) * ∏ i : inside with cover i = a, f i.val) ∧
      (∀ a ∈ positions, (Q a).natDegree ≤ H a*(P a).natDegree) ∧
      let F := positions.disjSum (I \ inside)
      ∀ n : ℕ,
        PowerSeries.coeff n ((combinedWindowFilter positions H P : Series) *
          ∏ i ∈ I, scalar i • f i) =
        (∏ i ∈ I, scalar i) *
          ∑ l ∈ F.finsuppAntidiag n with windowCapCondition positions H P l,
            ∏ i ∈ F, PowerSeries.coeff (l i) (windowFibreFactor Q f i) := by
  dsimp only
  let f (i : ι) := V (dilate i) (label i).series
  obtain ⟨inside,cover,read,valid,prefer,minimal,budget⟩ :=
    windowAssignInteriorMin I positions small H label dilate D k₀ count orders
  obtain ⟨Q,hq,hl,_⟩ := windowClearSeedFibres positions H hH (D*(k₀+1)) P W fact deg
    (univ : Finset inside) cover (fun i _ => (valid i).1) (fun i => label i.val)
    (fun i => dilate i.val) (fun i _ => ((read _).mp i.property).2.1)
    (fun i _ => positive _ ((read _).mp i.property).1) (fun i _ => (valid i).2)
    (fun j _ => budget j)
  have shape (a : π) (ha : a ∈ positions) : (Q a : Series) =
      (boxPolynomial (P a) (H a) : Series) * ∏ i : inside with cover i = a, f i.val :=
    (hl a ha).symm
  have insideSub : inside ⊆ I := fun i hi => ((read i).mp hi).1
  let F := positions.disjSum (I \ inside)
  refine ⟨inside,cover,Q,read,valid,prefer,minimal,shape,hq,?_⟩
  have productFactors :
      (combinedWindowFilter positions H P : Series) * (∏ i ∈ I, f i) =
        ∏ i ∈ F, windowFibreFactor Q f i := by
    have group : ∏ a ∈ positions, (Q a : Series) =
        (combinedWindowFilter positions H P : Series) * ∏ i ∈ inside, f i := by
      rw [prod_congr rfl shape,prod_mul_distrib]
      have box : (∏ a ∈ positions, (boxPolynomial (P a) (H a) : Series)) =
          (combinedWindowFilter positions H P : Series) :=
        (map_prod Polynomial.coeToPowerSeries.ringHom _ _).symm
      have un : (univ : Finset inside) = inside.attach := by ext i; simp
      rw [box,prod_fiberwise_of_maps_to (s := (univ : Finset inside)) (fun i _ => (valid i).1),
        un,prod_attach]
    change _ = ∏ i ∈ positions.disjSum (I \ inside), windowFibreFactor Q f i
    rw [Finset.prod_disjSum]
    change _ = (∏ a ∈ positions, (Q a : Series)) * ∏ i ∈ I \ inside, f i
    rw [group,mul_assoc,mul_comm (∏ i ∈ inside, f i),prod_sdiff insideSub]
  intro n
  have pull : (∏ i ∈ I, scalar i • f i) =
      (∏ i ∈ I, scalar i) • (∏ i ∈ I, f i) := by
    simp only [PowerSeries.smul_eq_C_mul,prod_mul_distrib,map_prod]
  rw [pull,mul_smul_comm,PowerSeries.coeff_smul,smul_eq_mul,productFactors,PowerSeries.coeff_prod]
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro l hl bad
  have no : ¬ windowCapCondition positions H P l := fun cap => bad (mem_filter.mpr ⟨hl,cap⟩)
  obtain ⟨a,ha,ex⟩ : ∃ a ∈ positions, H a*(P a).natDegree < l (.inl a) := by
    simpa [windowCapCondition,not_forall,not_le] using no
  apply prod_eq_zero (s := F) (i := Sum.inl a)
  · simpa [F] using ha
  · rw [windowFibreFactor,Sum.elim_inl,Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hq a ha).trans_lt ex)

end ArticleI.Manuscript
