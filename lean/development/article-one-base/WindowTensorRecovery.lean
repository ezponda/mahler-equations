import WindowRawContraction

/-! Recover the nonzero rational tensor entry after the local
conductor projections, using the same fixed set of slot labels. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients
set_option maxHeartbeats 1500000

variable {X Y : Type} [Fintype Y] {P₀ : MvPolynomial (X ⊕ Y) ℚ}

private theorem rayProduct (m : (X ⊕ Y) →₀ ℕ) (y : Y → ℂ) :
    (∏ j : RayCopy m, y j.1) = ∏ j : Y, y j^(m (.inr j)) := by
  let V := Σ j : Y, Fin (m (.inr j))
  calc
    _ = ∏ j ∈ @univ V Sigma.instFintype, y j.1 := by
      apply prod_congr (by ext; simp)
      intro _ _
      rfl
    _ = ∏ j : Y, ∏ _r : Fin (m (.inr j)), y j :=
      Fintype.prod_sigma (fun j : V => y j.1)
    _ = _ := by simp

/-- Dual rows are needed only on the indicated seed fibre.
Repeated occurrences of a variable contribute their full
multiplicity to the selected rational tensor coefficient. -/
theorem inverseRowsRecoverTensor (m₀ : P₀.support)
    (label : X → IntegralSeedLabel) (y : Y → ℂ)
    (T : MixedCopy m₀.val → Type) [∀ j, Fintype (T j)]
    (v : ∀ j, T j → X → ℂ) (l : ∀ j, T j → ℂ)
    (dual : ∀ j i, label j.1 = label i →
      (∑ t, l j t*v j t i) = if i = j.1 then 1 else 0) :
    let rays (n : (X ⊕ Y) →₀ ℕ) := Finsupp.comapDomain Sum.inr n Sum.inr_injective.injOn
    let multiplicity (m : P₀.support) :=
      ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val, if ∀ j, (σ j).1 = j.1 then (1:ℚ) else 0
    (∑ t : ∀ j, T j, (∏ j, l j (t j)) *
        ∑ m : P₀.support, ((P₀.coeff m.val:ℚ):ℂ) * (∏ i : RayCopy m.val, y i.1) *
          ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val,
            ∏ j, if label j.1 = label (σ j).1 then v j (t j) (σ j).1 else 0) =
      MvPolynomial.aeval y
        (∑ m : P₀.support, MvPolynomial.monomial (rays m.val) (P₀.coeff m.val*multiplicity m)) := by
  intro rays multiplicity
  let entry (m : P₀.support) (σ : MixedCopy m₀.val ≃ MixedCopy m.val)
      (j : MixedCopy m₀.val) (t : T j) : ℂ :=
    if label j.1 = label (σ j).1 then v j t (σ j).1 else 0
  let f (m : P₀.support) : ℂ := ((P₀.coeff m.val:ℚ):ℂ) * ∏ i : RayCopy m.val, y i.1
  change (∑ t : ∀ j, T j, (∏ j, l j (t j)) * ∑ m, f m * ∑ σ,
      ∏ j, entry m σ j (t j)) = _
  have contract (m : P₀.support) (σ : MixedCopy m₀.val ≃ MixedCopy m.val) :
      (∑ t : ∀ j, T j, (∏ j, l j (t j)) * ∏ j, entry m σ j (t j)) =
        if ∀ j, (σ j).1 = j.1 then 1 else 0 := by
    have read (j : MixedCopy m₀.val) :
        (∑ t, l j t*entry m σ j t) = if (σ j).1 = j.1 then 1 else 0 := by
      by_cases h : label j.1 = label (σ j).1
      · simpa only [entry,if_pos h] using dual j (σ j).1 h
      · have d : (σ j).1 ≠ j.1 := fun eq => h (congrArg label eq).symm
        simp only [entry,if_neg h,mul_zero,sum_const_zero,if_neg d]
    calc
      _ = ∑ t : ∀ j, T j, ∏ j, l j (t j)*entry m σ j (t j) :=
        sum_congr rfl fun _ _ => (prod_mul_distrib).symm
      _ = ∏ j, ∑ t, l j t * entry m σ j t := by
        have read := (Fintype.prod_sum (fun j (t : T j) => l j t * entry m σ j t)).symm
        refine Eq.trans ?_ read
        apply sum_congr (by ext; simp)
        intro _ _
        rfl
      _ = _ := by
        simp_rw [read]
        simp only [prod_boole,mem_univ,true_implies]
  have move (t : ∀ j, T j) :
      (∏ j, l j (t j)) * (∑ m, f m * ∑ σ, ∏ j, entry m σ j (t j)) =
      ∑ m, f m * ∑ σ, (∏ j, l j (t j)) * ∏ j, entry m σ j (t j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    rw [← mul_sum]
    exact mul_left_comm _ _ _
  simp_rw [move]
  rw [sum_comm,map_sum]
  apply sum_congr rfl
  intro m _
  rw [← mul_sum,sum_comm]
  simp_rw [contract]
  rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun j => pow_zero (y j))]
  simp only [rays,Finsupp.comapDomain_apply,map_mul]
  have cast (q : ℚ) : algebraMap ℚ ℂ q = (q:ℂ) := by rfl
  rw [cast,cast,← rayProduct m.val y]
  have mult : ((multiplicity m:ℚ):ℂ) =
      ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val, if ∀ j, (σ j).1 = j.1 then (1:ℂ) else 0 := by
    unfold multiplicity
    rw [Rat.cast_sum]
    apply sum_congr rfl
    intro σ _
    split <;> simp
  rw [mult]
  unfold f
  exact mul_right_comm (G := ℂ) _ _ _

end ArticleI.Manuscript.WindowRawArrays
