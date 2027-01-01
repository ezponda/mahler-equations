import WindowRawLabelsBijection

/-! The finite signed coefficient sum over original labelled degree
assignments. The reindexing keeps the terms of a cancelled fibre
together until the polynomial cap has been applied. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
set_option maxHeartbeats 1500000
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (d : CappedOuter e p positions small H P)

def CappedOuter.subtotals (n : ℕ) : Finset ((π ⊕ copies m) →₀ ℕ) :=
  letI : DecidableEq (copies m) := Classical.decEq _
  (positions.disjSum (univ \ d.inside)).finsuppAntidiag n |>.filter
    (windowCapCondition positions H P)

def CappedOuter.choices (l : (π ⊕ copies m) →₀ ℕ) :
    Finset (∀ a ∈ positions, Option d.inside →₀ ℕ) :=
  letI : DecidableEq (copies m) := Classical.decEq _
  positions.pi (fun a => (d.fibreLabels a).finsuppAntidiag (l (.inl a)))

abbrev CappedOuter.Labels (n : ℕ) := Σ l : d.subtotals n, d.choices l.val

def CappedOuter.labelWeight {n : ℕ} (a : d.Labels n) : K :=
  (∏ k : positions, d.fibreWeight k.val (a.2.val k.val k.property)) *
    ∏ j ∈ univ \ d.inside, PowerSeries.coeff (a.1.val (.inr j))
      (V (dilateAt e p j) (seedAt e p j).series)

abbrev CappedOuter.NonzeroLabels (n : ℕ) := {a : d.Labels n // d.labelWeight a ≠ 0}

theorem CappedOuter.subtotals_read {n : ℕ} (l : d.subtotals n) :
    l.val ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n ∧
      windowCapCondition positions H P l.val := by
  let test (inst : DecidableEq (copies m)) : Prop :=
    letI : DecidableEq (copies m) := inst
    l.val ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n ∧
      windowCapCondition positions H P l.val
  exact Eq.mp (congrArg test (Subsingleton.elim (Classical.decEq _) inferInstance))
    (mem_filter.mp l.property)

theorem CappedOuter.subtotals_mem {n : ℕ} {l : (π ⊕ copies m) →₀ ℕ} :
    l ∈ d.subtotals n ↔ l ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n ∧
      windowCapCondition positions H P l := by
  constructor
  · intro h
    exact d.subtotals_read ⟨l,h⟩
  · intro h
    let test (inst : DecidableEq (copies m)) : Prop :=
      letI : DecidableEq (copies m) := inst
      l ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n ∧
        windowCapCondition positions H P l
    let originalEq : DecidableEq (copies m) := inferInstance
    have instEq : originalEq = Classical.decEq (copies m) := Subsingleton.elim _ _
    exact mem_filter.mpr (Eq.mp (congrArg test instEq) h)

theorem CappedOuter.choices_mem {l : (π ⊕ copies m) →₀ ℕ}
    (a : ∀ k ∈ positions, Option d.inside →₀ ℕ) :
    a ∈ d.choices l ↔ ∀ k hk, a k hk ∈ (d.fibreLabels k).finsuppAntidiag (l (.inl k)) := by
  let test (inst : DecidableEq (copies m)) : Prop :=
    letI : DecidableEq (copies m) := inst
    ∀ k hk, a k hk ∈ (d.fibreLabels k).finsuppAntidiag (l (.inl k))
  let originalEq : DecidableEq (copies m) := inferInstance
  have instEq : Classical.decEq (copies m) = originalEq := Subsingleton.elim _ _
  have read : a ∈ d.choices l ↔ test (Classical.decEq (copies m)) := Finset.mem_pi
  exact read.trans (iff_of_eq (congrArg test instEq))

def CappedOuter.toSupported {n : ℕ} (a : d.NonzeroLabels n) : SupportedTerm d n where
  val :=
    { outer := a.val.1.val
      degree := (mem_finsuppAntidiag.mp (d.subtotals_read a.val.1).1).1
      cap := (d.subtotals_read a.val.1).2
      localDegrees := fun j => a.val.2.val j.val j.property
      localDegree := fun j => (d.choices_mem _).mp a.val.2.property j.val j.property
      nonzeroBox := fun j z => (left_ne_zero_of_mul a.property) (prod_eq_zero (mem_univ j) z)
      nonzeroExterior := fun j hj z => (right_ne_zero_of_mul a.property)
        (prod_eq_zero (mem_sdiff.mpr ⟨mem_univ j,hj⟩) z) }
  property := (d.subtotals_read a.val.1).1

def SupportedTerm.toNonzeroLabels {n : ℕ} (r : SupportedTerm d n) :
    d.NonzeroLabels n := by
  let l : d.subtotals n := ⟨r.val.outer,d.subtotals_mem.mpr ⟨r.property,r.val.cap⟩⟩
  let q : d.choices l.val := ⟨fun a ha => r.val.localDegrees ⟨a,ha⟩,
    (d.choices_mem _).mpr (fun a ha => r.val.localDegree ⟨a,ha⟩)⟩
  refine ⟨⟨l,q⟩,?_⟩
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun a _ => r.val.nonzeroBox a))
    (Finset.prod_ne_zero_iff.mpr (fun j hj => r.val.nonzeroExterior j (mem_sdiff.mp hj).2))

def CappedOuter.termEquiv (n : ℕ) : d.NonzeroLabels n ≃ SupportedTerm d n where
  toFun := d.toSupported
  invFun := SupportedTerm.toNonzeroLabels d
  left_inv := by
    rintro ⟨⟨⟨l,hl⟩,⟨q,hq⟩⟩,hw⟩
    rfl
  right_inv := by
    rintro ⟨⟨l,hl,cap,q,hq,box,ext⟩,hw⟩
    rfl

instance CappedOuter.originalDegreesFinite (n : ℕ) : Fintype (OriginalDegrees d n) :=
  Fintype.ofEquiv (d.NonzeroLabels n) ((d.termEquiv n).trans (retainedLabelsEquiv d n))

set_option linter.style.haveILetI false in
/-- The finite signed sum after the local convolution reindexing.
The remaining indices are exactly Taylor degrees and filter degrees. -/
theorem CappedOuter.coefficientByOriginalDegrees (n : ℕ) :
    d.coefficient e n = (∏ i : copies m, scalarAt e p i) *
      ∑ a : OriginalDegrees d n, a.weight d := by
  letI : DecidableEq (copies m) := Classical.decEq _
  have reindex : (∑ l ∈ d.subtotals n,
      (∑ q ∈ d.choices l, ∏ a ∈ positions.attach, d.fibreWeight a.val (q a.val a.property)) *
      ∏ j ∈ univ \ d.inside, PowerSeries.coeff (l (.inr j))
        (V (dilateAt e p j) (seedAt e p j).series)) =
      ∑ a : d.Labels n, d.labelWeight a := by
    rw [Fintype.sum_sigma]
    conv_lhs => rw [← sum_attach (d.subtotals n)]
    apply sum_congr (by ext; simp)
    intro l _
    rw [sum_mul]
    conv_lhs => rw [← sum_attach (d.choices l.val)]
    apply sum_congr (by ext; simp)
    intro q _
    rw [CappedOuter.labelWeight]
    congr 1
    apply prod_congr (by ext; simp)
    intro x _
    rfl
  let equiv := (d.termEquiv n).trans (retainedLabelsEquiv d n)
  have read : (∑ a : d.Labels n, d.labelWeight a) = ∑ a : OriginalDegrees d n, a.weight d :=
    calc
      _ = ∑ a : d.NonzeroLabels n, d.labelWeight a.val :=
        (Finset.sum_filter_ne_zero _).symm.trans
          (Finset.sum_subtype _ (fun x => by simp) _)
      _ = _ := Fintype.sum_equiv equiv _ _ (by
        intro a
        change d.labelWeight a.val = ((d.toSupported a).read d).weight d
        rw [SupportedTerm.read_weight]
        rfl)
  have together := reindex.trans read
  exact (d.coefficientByRawFibres n).trans
    (congrArg (fun c : K => (∏ i : copies m, scalarAt e p i) * c) together)

end ArticleI.Manuscript.WindowRawArrays
