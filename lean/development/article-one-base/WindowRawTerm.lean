import WindowFibreTerms

/-! Flatten the labels of a retained summand without introducing an
extra summation index or choosing a minimal partition. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (d : CappedOuter e p positions small H P)

/-- Labels of one raw summand of the retained expansion. Each local
antidiagonal is already part of the Cartesian sum. -/
structure RetainedTerm (n : ℕ) where
  outer : (π ⊕ copies m) →₀ ℕ
  degree : ∑ i ∈ positions.disjSum (univ \ d.inside), outer i = n
  cap : windowCapCondition positions H P outer
  localDegrees : ∀ _a : positions, Option d.inside →₀ ℕ
  localDegree : ∀ a : positions, localDegrees a ∈
    (d.fibreLabels a.val).finsuppAntidiag (outer (.inl a.val))
  nonzeroBox : ∀ a : positions, d.fibreWeight a.val (localDegrees a) ≠ 0
  nonzeroExterior : ∀ i ∉ d.inside, PowerSeries.coeff (outer (.inr i))
    (V (dilateAt e p i) (seedAt e p i).series) ≠ 0

variable {d} {n : ℕ} (term : RetainedTerm d n)

/-- Taylor degree of an original occurrence, recovered from its own
box fibre or the exterior part of the outer antidiagonal. -/
def RetainedTerm.seedDegree (i : copies m) : ℕ :=
  if hi : i ∈ d.inside then
    term.localDegrees ⟨d.cover ⟨i,hi⟩,(d.valid ⟨i,hi⟩).1⟩ (some ⟨i,hi⟩)
  else term.outer (.inr i)

/-- The filter factor contributes a degree at each present position. -/
def RetainedTerm.shiftDegree (a : positions) : ℕ := term.localDegrees a none

theorem RetainedTerm.seedDegreeInside (i : d.inside) :
    term.seedDegree i.val =
      term.localDegrees ⟨d.cover i,(d.valid i).1⟩ (some i) := by
  simp [RetainedTerm.seedDegree,i.property]

/-- Every mixed or ray occurrence contributes its actual Taylor
coefficient, nonzero before any sum across raw terms. -/
theorem RetainedTerm.nonzeroSeed (i : copies m) :
    PowerSeries.coeff (term.seedDegree i) (V (dilateAt e p i) (seedAt e p i).series) ≠ 0 := by
  by_cases hi : i ∈ d.inside
  · rw [RetainedTerm.seedDegreeInside term ⟨i,hi⟩]
    let a : positions := ⟨d.cover ⟨i,hi⟩,(d.valid ⟨i,hi⟩).1⟩
    intro z
    apply term.nonzeroBox a
    apply prod_eq_zero (s := d.fibreLabels a.val) (i := some ⟨i,hi⟩)
    · simp [CappedOuter.fibreLabels,a]
    · exact z
  · simpa only [RetainedTerm.seedDegree,dif_neg hi] using term.nonzeroExterior i hi

theorem RetainedTerm.seedIndex (i : copies m) :
    ∃ t : ℕ, 0 < t ∧ term.seedDegree i = t*dilateAt e p i ∧
      PowerSeries.coeff t (seedAt e p i).series ≠ 0 := by
  have pos : 0 < dilateAt e p i :=
    Nat.mul_pos ((e i.val.1).smoothPositive (chooseTag e p i))
      ((e i.val.1).initialPositive (chooseTag e p i))
  obtain ⟨t,tp,eq,nz,_,_⟩ := (seedAt e p i).nonzeroDilatedDegree pos (term.nonzeroSeed i)
  exact ⟨t,tp,eq,nz⟩

theorem RetainedTerm.shiftIndex (a : positions) (Hp : 0 < H a.val) :
    ∃ c ∈ (P a.val).support, term.shiftDegree a = c*H a.val :=
  (d.filterIndex a.val Hp (term.localDegrees a) (term.nonzeroBox a)).imp
    (fun _ h => ⟨h.1,h.2.1⟩)

/-- Each chosen raw tuple satisfies the original total degree
equation. The sum of labelled boxes and occurrences has no witness
multiplicity. -/
theorem RetainedTerm.totalDegree :
    (∑ a : positions, term.shiftDegree a) + (∑ i : copies m, term.seedDegree i) = n := by
  have localSum (a : positions) : term.outer (.inl a.val) =
      term.shiftDegree a + ∑ i : d.inside with d.cover i = a.val, term.seedDegree i.val := by
    have eq := (mem_finsuppAntidiag.mp (term.localDegree a)).1
    rw [CappedOuter.fibreLabels,sum_insert (by simp),sum_map] at eq
    rw [← eq]
    congr 1
    apply sum_congr rfl
    intro i hi
    have id := (mem_filter.mp hi).2
    have aEq : (⟨d.cover i,(d.valid i).1⟩ : positions) = a := Subtype.ext id
    rw [term.seedDegreeInside i,aEq]
    rfl
  have group : (∑ a ∈ positions, term.outer (.inl a)) =
      (∑ a : positions, term.shiftDegree a) + ∑ i ∈ d.inside, term.seedDegree i := by
    rw [← sum_attach positions,show positions.attach = (univ : Finset positions) by ext a; simp,
      sum_congr rfl (fun a _ => localSum a),sum_add_distrib]
    let cover : d.inside → positions := fun i => ⟨d.cover i,(d.valid i).1⟩
    have hf (a : positions) : (univ.filter fun i : d.inside => d.cover i = a.val) =
        univ.filter (fun i : d.inside => cover i = a) := by
      ext i
      simp [cover,Subtype.ext_iff]
    congr 1
    simp_rw [hf]
    rw [sum_fiberwise_of_maps_to (fun i _ => mem_univ (cover i))]
    exact sum_attach _ _
  have ext : (∑ i ∈ univ \ d.inside, term.outer (.inr i)) =
      ∑ i ∈ univ \ d.inside, term.seedDegree i := by
    apply sum_congr rfl
    intro i hi
    simp [RetainedTerm.seedDegree,(mem_sdiff.mp hi).2]
  have balance := term.degree
  rw [sum_disjSum,group,ext,add_assoc,add_comm (∑ i ∈ d.inside, term.seedDegree i),
    sum_sdiff (subset_univ _)] at balance
  exact balance

end ArticleI.Manuscript.WindowRawArrays
