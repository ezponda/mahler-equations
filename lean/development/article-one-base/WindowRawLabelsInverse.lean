import WindowRawLabelsUnique

/-! Reconstruction of a kept raw coefficient label from its original
Taylor and filter degrees. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (d : CappedOuter e p positions small H P)

theorem RetainedTerm.fromRawDegrees (n : ℕ) (seed : copies m → ℕ) (shift : positions → ℕ)
    (degree : (∑ a : positions, shift a)+(∑ i : copies m, seed i) = n)
    (cap : ∀ a : positions, shift a + (∑ i : d.inside with d.cover i = a.val, seed i.val) ≤
      H a.val*(P a.val).natDegree)
    (nonzeroBox : ∀ a : positions, (boxPolynomial (P a.val) (H a.val)).coeff (shift a) ≠ 0)
    (nonzeroSeed : ∀ i, PowerSeries.coeff (seed i)
      (V (dilateAt e p i) (seedAt e p i).series) ≠ 0) :
    ∃ r : RetainedTerm d n, r.outer ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n ∧
      (∀ i, r.seedDegree i = seed i) ∧ (∀ a, r.shiftDegree a = shift a) := by
  let loc (a : positions) : Option d.inside →₀ ℕ :=
    Finsupp.onFinset (d.fibreLabels a.val)
      (fun i => if i ∈ d.fibreLabels a.val then i.elim (shift a) (fun j => seed j.val) else 0)
      (fun i hi => by by_contra miss; exact hi (if_neg miss))
  have read (a : positions) (i : Option d.inside) (hi : i ∈ d.fibreLabels a.val) :
      loc a i = i.elim (shift a) (fun j => seed j.val) := by simp [loc,hi]
  let F := positions.disjSum (univ \ d.inside)
  let degreeAt (a : positions) := shift a + ∑ j : d.inside with d.cover j = a.val, seed j.val
  let outerIndex : (π ⊕ copies m) → ℕ
    | .inl a => if ha : a ∈ positions then degreeAt ⟨a,ha⟩ else 0
    | .inr i => if i ∈ d.inside then 0 else seed i
  have supported (x : π ⊕ copies m) (hx : outerIndex x ≠ 0) : x ∈ F := by
    cases x with
    | inl a =>
      by_cases ha : a ∈ positions
      · simpa [F] using ha
      · exact (hx (by simp [outerIndex,ha])).elim
    | inr i =>
      by_cases hi : i ∈ d.inside
      · exact (hx (by simp [outerIndex,hi])).elim
      · simp [F,hi]
  let outer := Finsupp.onFinset F outerIndex supported
  have readOuter (x) : outer x = outerIndex x := rfl
  have left (a : positions) : outer (.inl a.val) = degreeAt a := by
    simp [readOuter,outerIndex,a.property]
  have right (i : copies m) (hi : i ∉ d.inside) : outer (.inr i) = seed i := by
    simp [readOuter,outerIndex,hi]
  have insideTotal (a : positions) : (∑ i ∈ d.fibreLabels a.val, loc a i) = degreeAt a := by
    have readSum : (∑ i ∈ d.fibreLabels a.val, loc a i) =
        ∑ i ∈ d.fibreLabels a.val, i.elim (shift a) (fun j => seed j.val) :=
      sum_congr rfl (read a)
    rw [readSum,CappedOuter.fibreLabels,sum_insert (by simp),sum_map]
    rfl
  have localMem (a : positions) : loc a ∈
      (d.fibreLabels a.val).finsuppAntidiag (outer (.inl a.val)) := by
    apply mem_finsuppAntidiag.mpr
    exact ⟨(insideTotal a).trans (left a).symm,Finsupp.support_onFinset_subset⟩
  have total : ∑ i ∈ F, outer i = n := by
    unfold F
    rw [sum_disjSum,← sum_attach positions,show positions.attach = (univ : Finset positions) by
      ext a; simp, sum_congr rfl (fun a _ => left a),show
        (∑ i ∈ univ \ d.inside, outer (.inr i)) = ∑ i ∈ univ \ d.inside, seed i from
        sum_congr rfl (fun i hi => right i (mem_sdiff.mp hi).2)]
    unfold degreeAt
    rw [sum_add_distrib,add_assoc]
    let cover : d.inside → positions := fun i => ⟨d.cover i,(d.valid i).1⟩
    have filterEq (a : positions) : (univ.filter fun i : d.inside => d.cover i = a.val) =
        univ.filter (fun i : d.inside => cover i = a) := by ext i; simp [cover,Subtype.ext_iff]
    simp_rw [filterEq]
    have inner : (∑ i : d.inside, seed i.val) = ∑ i ∈ d.inside, seed i := by
      rw [show (univ : Finset d.inside) = d.inside.attach by ext i; simp,sum_attach]
    rw [sum_fiberwise_of_maps_to (fun i _ => mem_univ (cover i)),inner,
      add_comm (∑ i ∈ d.inside, seed i),sum_sdiff (subset_univ _),degree]
  have nzBox (a : positions) : d.fibreWeight a.val (loc a) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    rw [read a i hi]
    cases i with
    | none =>
      change PowerSeries.coeff (shift a) ((boxPolynomial (P a.val) (H a.val) : Polynomial K) : Series) ≠ 0
      rw [Polynomial.coeff_coe]
      exact nonzeroBox a
    | some i =>
      exact nonzeroSeed i.val
  let r : RetainedTerm d n := ⟨outer,total,(fun a ha => (left ⟨a,ha⟩).trans_le (cap ⟨a,ha⟩)),
    loc,localMem,nzBox,(fun i hi => by rw [right i hi]; exact nonzeroSeed i)⟩
  refine ⟨r,mem_finsuppAntidiag.mpr ⟨total,Finsupp.support_onFinset_subset (hf := supported)⟩,?_,?_⟩
  · intro i
    by_cases hi : i ∈ d.inside
    · rw [r.seedDegreeInside ⟨i,hi⟩]
      exact read _ _ (by simp [CappedOuter.fibreLabels])
    · exact (dif_neg hi).trans (right i hi)
  · intro a
    exact read a none (by simp [CappedOuter.fibreLabels])

end ArticleI.Manuscript.WindowRawArrays
