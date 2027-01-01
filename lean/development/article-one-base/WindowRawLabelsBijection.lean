import WindowRawLabelsInverse

/-! Equivalence of the retained convolution labels and original
degree assignments for a fixed choice of outer labels. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (d : CappedOuter e p positions small H P)

structure OriginalDegrees (n : ℕ) where
  seed : copies m → ℕ
  shift : positions → ℕ
  degree : (∑ a : positions, shift a)+(∑ i : copies m, seed i) = n
  cap : ∀ a : positions, shift a + (∑ i : d.inside with d.cover i = a.val, seed i.val) ≤
    H a.val*(P a.val).natDegree
  nonzeroBox : ∀ a : positions, (boxPolynomial (P a.val) (H a.val)).coeff (shift a) ≠ 0
  nonzeroSeed : ∀ i, PowerSeries.coeff (seed i)
    (V (dilateAt e p i) (seedAt e p i).series) ≠ 0

def SupportedTerm (n : ℕ) :=
  {r : RetainedTerm d n // r.outer ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n}

def SupportedTerm.read {n : ℕ} (t : SupportedTerm d n) : OriginalDegrees d n where
  seed := t.val.seedDegree
  shift := t.val.shiftDegree
  degree := t.val.totalDegree
  cap := fun a => by
    let r := t.val
    have eq := (mem_finsuppAntidiag.mp (r.localDegree a)).1
    rw [CappedOuter.fibreLabels,sum_insert (by simp),sum_map] at eq
    have id : (∑ i : d.inside with d.cover i = a.val, r.localDegrees a (some i)) =
        ∑ i : d.inside with d.cover i = a.val, r.seedDegree i.val := by
      apply sum_congr rfl
      intro i hi
      have box : (⟨d.cover i,(d.valid i).1⟩ : positions) = a := Subtype.ext (mem_filter.mp hi).2
      rw [r.seedDegreeInside i,box]
    change r.localDegrees a none + (∑ i : d.inside with d.cover i = a.val,
      r.localDegrees a (some i)) = r.outer (.inl a.val) at eq
    rw [id] at eq
    exact eq.trans_le (r.cap a.val a.property)
  nonzeroBox := fun a => by
    have nz : PowerSeries.coeff (t.val.localDegrees a none) (d.fibreFactor a.val none) ≠ 0 :=
      fun z => t.val.nonzeroBox a (prod_eq_zero (by simp [CappedOuter.fibreLabels]) z)
    simpa only [CappedOuter.fibreFactor,Polynomial.coeff_coe,RetainedTerm.shiftDegree] using nz
  nonzeroSeed := t.val.nonzeroSeed

def OriginalDegrees.weight {n : ℕ} (a : OriginalDegrees d n) : K :=
  (∏ k : positions, (boxPolynomial (P k.val) (H k.val)).coeff (a.shift k)) *
    ∏ j : copies m, PowerSeries.coeff (a.seed j)
      (V (dilateAt e p j) (seedAt e p j).series)

def SupportedTerm.weight {n : ℕ} (r : SupportedTerm d n) : K :=
  (∏ k : positions, d.fibreWeight k.val (r.val.localDegrees k)) *
    ∏ j ∈ univ \ d.inside, PowerSeries.coeff (r.val.outer (.inr j))
      (V (dilateAt e p j) (seedAt e p j).series)

/-- Reindexing preserves the signed Taylor weight. Each position
contributes its filter coefficient exactly once. -/
theorem SupportedTerm.read_weight {n : ℕ} (t : SupportedTerm d n) :
    (t.read d).weight d = t.weight d := by
  let r := t.val
  let f (i : copies m) := PowerSeries.coeff (r.seedDegree i)
    (V (dilateAt e p i) (seedAt e p i).series)
  let c (a : positions) := (boxPolynomial (P a.val) (H a.val)).coeff (r.shiftDegree a)
  have read (a : positions) : d.fibreWeight a.val (r.localDegrees a) =
      c a * (∏ i : d.inside with d.cover i = a.val, f i.val) := by
    unfold CappedOuter.fibreWeight
    rw [CappedOuter.fibreLabels,prod_insert (by simp),prod_map]
    congr 1
    · exact Polynomial.coeff_coe _ _
    · apply prod_congr rfl
      intro i hi
      have box : (⟨d.cover i,(d.valid i).1⟩ : positions) = a := Subtype.ext (mem_filter.mp hi).2
      have eq := r.seedDegreeInside i
      rw [box] at eq
      change PowerSeries.coeff (r.localDegrees a (some i))
        (V (dilateAt e p i.val) (seedAt e p i.val).series) = f i.val
      rw [← eq]
  have group : (∏ a : positions, d.fibreWeight a.val (r.localDegrees a)) =
      (∏ a : positions, c a) * ∏ i ∈ d.inside, f i := by
    rw [prod_congr rfl (fun a _ => read a),prod_mul_distrib]
    let cover : d.inside → positions := fun i => ⟨d.cover i,(d.valid i).1⟩
    have fibre (a : positions) : (univ.filter fun i : d.inside => d.cover i = a.val) =
        univ.filter (fun i : d.inside => cover i = a) := by ext i; simp [cover,Subtype.ext_iff]
    simp_rw [fibre]
    rw [prod_fiberwise_of_maps_to (fun i _ => mem_univ (cover i))]
    congr 1
    rw [← prod_attach d.inside f]
    apply prod_congr (by ext i; simp)
    intro i _
    rfl
  have ext : (∏ j ∈ univ \ d.inside, PowerSeries.coeff (r.outer (.inr j))
      (V (dilateAt e p j) (seedAt e p j).series)) = ∏ j ∈ univ \ d.inside, f j := by
    apply prod_congr rfl
    intro j hj
    simp [f,RetainedTerm.seedDegree,(mem_sdiff.mp hj).2]
  change ((∏ a : positions, c a) * ∏ i : copies m, f i) =
    (∏ a : positions, d.fibreWeight a.val (r.localDegrees a)) * _
  rw [group,ext,mul_assoc,mul_comm (∏ i ∈ d.inside, f i),prod_sdiff (subset_univ _)]

private theorem sameRetainedTerm {n : ℕ} {r t : RetainedTerm d n}
    (outer : r.outer = t.outer) (localEq : r.localDegrees = t.localDegrees) : r = t := by
  cases r
  cases t
  cases outer
  cases localEq
  rfl

private theorem sameOriginalDegrees {n : ℕ} {r t : OriginalDegrees d n}
    (seed : r.seed = t.seed) (shift : r.shift = t.shift) : r = t := by
  cases r
  cases t
  cases seed
  cases shift
  rfl

/-- Each admissible original tuple occurs once in the retained
convolution, for this fixed tuple of dilation and seed labels. -/
def retainedLabelsEquiv (n : ℕ) : SupportedTerm d n ≃ OriginalDegrees d n :=
  Equiv.ofBijective (SupportedTerm.read d) (by
    constructor
    · intro r t same
      have seed := congrArg OriginalDegrees.seed same
      have shift := congrArg OriginalDegrees.shift same
      obtain ⟨eq₁,eq₂⟩ := r.val.rawLabelsUnique t.val r.property t.property
        (fun i => congrFun seed i) (fun a => congrFun shift a)
      exact Subtype.ext (sameRetainedTerm d eq₁ eq₂)
    · intro q
      obtain ⟨r,support,seed,shift⟩ :=
        RetainedTerm.fromRawDegrees d n q.seed q.shift q.degree q.cap q.nonzeroBox q.nonzeroSeed
      exact ⟨⟨r,support⟩,sameOriginalDegrees d (funext seed) (funext shift)⟩)

end ArticleI.Manuscript.WindowRawArrays
