import WindowCopyPartition

/-! Select the top mixed monomial using the original support. Every
statistic is counted with occurrence multiplicity. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y : Type}
variable (label : X → IntegralSeedLabel)

def regularCopies (m : (X ⊕ Y) →₀ ℕ) : Finset (MixedCopy m) :=
  univ.filter (fun i => label i.1 ≠ .impulse)

def conductorOfCopy (m : (X ⊕ Y) →₀ ℕ) (i : MixedCopy m) : ℕ :=
  if label i.1 = .impulse then 0 else (label i.1).conductor

def conductorSum (m : (X ⊕ Y) →₀ ℕ) : ℕ :=
  ∑ i : MixedCopy m, conductorOfCopy label m i

structure WindowTop (P : MvPolynomial (X ⊕ Y) ℚ) (m : P.support) : Prop where
  positive : 0 < Fintype.card (MixedCopy m.val)
  mixed : ∀ n : P.support, Fintype.card (MixedCopy n.val) ≤ Fintype.card (MixedCopy m.val)
  regular : ∀ n : P.support, Fintype.card (MixedCopy n.val) = Fintype.card (MixedCopy m.val) →
    (regularCopies label n.val).card ≤ (regularCopies label m.val).card
  conductor : ∀ n : P.support, Fintype.card (MixedCopy n.val) = Fintype.card (MixedCopy m.val) →
    (regularCopies label n.val).card = (regularCopies label m.val).card →
    conductorSum label n.val ≤ conductorSum label m.val

theorem chooseRawTop (P : MvPolynomial (X ⊕ Y) ℚ)
    (mixed : ¬ (P.vars : Set (X ⊕ Y)) ⊆ Set.range Sum.inr) :
    ∃ m : P.support, WindowTop label P m := by
  obtain ⟨j,hj,hno⟩ := Set.not_subset.mp mixed
  obtain ⟨a,ha,hs⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
  have pos : 0 < Fintype.card (MixedCopy a) := by
    cases j with
    | inr j => exact (hno ⟨j,rfl⟩).elim
    | inl i =>
      exact Fintype.card_pos_iff.mpr ⟨⟨i,⟨0,Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)⟩⟩⟩
  let d (a : (X ⊕ Y) →₀ ℕ) := Fintype.card (MixedCopy a)
  let r (a : (X ⊕ Y) →₀ ℕ) := (regularCopies label a).card
  obtain ⟨x,hx,maxD⟩ := exists_max_image P.support d ⟨a,ha⟩
  let U := P.support.filter fun q => d q = d x
  obtain ⟨y,hy,maxR⟩ := exists_max_image U r ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let V := U.filter fun q => r q = r y
  obtain ⟨z,hz,maxF⟩ := exists_max_image V (conductorSum label) ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  obtain ⟨hzU,hzr⟩ := mem_filter.mp hz
  obtain ⟨hzP,hzd⟩ := mem_filter.mp hzU
  refine ⟨⟨z,hzP⟩,⟨?_,?_,?_,?_⟩⟩
  · exact (pos.trans_le (maxD a ha)).trans_eq hzd.symm
  · intro j
    exact (maxD j.val j.property).trans_eq hzd.symm
  · intro j hj
    exact (maxR j.val (mem_filter.mpr ⟨j.property,hj.trans hzd⟩)).trans_eq hzr.symm
  · intro j hd hr
    exact maxF j.val (mem_filter.mpr ⟨mem_filter.mpr ⟨j.property,hd.trans hzd⟩,hr.trans hzr⟩)

private def sameVariableFibre (m : (X ⊕ Y) →₀ ℕ) (i : X) :
    {a : MixedCopy m // a.1 = i} ≃ Fin (m (.inl i)) where
  toFun a := a.property ▸ a.val.2
  invFun a := ⟨⟨i,a⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,k⟩,eq⟩
    change j = i at eq
    subst j
    rfl
  right_inv := fun _ => rfl

/-- An equivalence preserves the multiplicities of each variable
when it preserves the underlying variable of every occurrence. -/
theorem mixedExponentsEq {m n : (X ⊕ Y) →₀ ℕ} (a : MixedCopy m ≃ MixedCopy n)
    (h : ∀ j, (a j).1 = j.1) (i : X) : m (.inl i) = n (.inl i) := by
  let b := Equiv.subtypeEquiv a (p := fun j => j.1 = i) (q := fun j => j.1 = i)
    (fun j => by rw [h])
  let c := (sameVariableFibre m i).symm.trans (b.trans (sameVariableFibre n i))
  simpa only [Fintype.card_fin] using Fintype.card_congr c

/-- The nonzero coefficient at the selected ray exponent is the
original coefficient times the number of copies of its labelling.
All these multiplicities are positive natural integers. -/
theorem selectedRawTensorNonzero (P : MvPolynomial (X ⊕ Y) ℚ) (m : P.support) :
    let rays (n : (X ⊕ Y) →₀ ℕ) := Finsupp.comapDomain Sum.inr n Sum.inr_injective.injOn
    let multiplicity (n : P.support) :=
      ∑ a : MixedCopy m.val ≃ MixedCopy n.val, if ∀ j, (a j).1 = j.1 then (1:ℚ) else 0
    (∑ n : P.support, MvPolynomial.monomial (rays n.val) (P.coeff n.val*multiplicity n)) ≠ 0 := by
  intro rays multiplicity zero
  have eq := congrArg (fun Q : MvPolynomial Y ℚ => Q.coeff (rays m.val)) zero
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, Finsupp.zero_apply] at eq
  have pos : 0 < multiplicity m := by
    apply sum_pos'
    · intro a _
      split <;> norm_num
    · exact ⟨Equiv.refl _,mem_univ _,by simp⟩
  rw [sum_eq_single_of_mem m (mem_univ m)] at eq
  · rw [if_pos rfl] at eq
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp m.property) pos.ne') eq
  · intro n _ nm
    by_cases same : rays n.val = rays m.val
    · rw [if_pos same]
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro a _
      apply if_neg
      intro fixed
      apply nm
      apply Subtype.ext
      ext j
      cases j with
      | inl i => exact (mixedExponentsEq a fixed i).symm
      | inr i => exact congrArg (fun u : Y →₀ ℕ => u i) same
    · rw [if_neg same]

end ArticleI.Manuscript.WindowRawArrays
