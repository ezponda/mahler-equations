import WindowRegularRestore

/-! The operator tag of a near choice is fixed by the row exponents
and the shifted primes, independently of the multiplier and cutoff. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {B : ℕ}

def NearChoices.mask (d : NearChoices S B) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => if p ∈ d.active then 1 else 0)

theorem NearChoices.mask_index (d : NearChoices S B) :
    index S d.mask = d.multiplier := by
  unfold index NearChoices.multiplier NearChoices.mask
  change (∏ p : S, p.val^(if p ∈ d.active then (1:ℕ) else 0)) = _
  calc
    _ = ∏ p : S, if p ∈ d.active then p.val else 1 := by
      apply prod_congr rfl
      intro p _
      split <;> simp
    _ = _ := by
      rw [← prod_filter]
      congr 1
      ext p
      simp

theorem NearChoices.operator_index (hs : PrimeSet S) (d : NearChoices S B) (a : S →₀ ℕ)
    (present : ∀ p ∈ d.active, 0 < a p) :
    index S (a-d.mask) = index S a/d.multiplier := by
  have mask (p : S) : d.mask p ≤ a p := by
    change (if p ∈ d.active then (1:ℕ) else 0) ≤ a p
    split
    · exact present p ‹_›
    · exact Nat.zero_le _
  have split : a-d.mask+d.mask = a := by
    ext p
    rw [Finsupp.add_apply,Finsupp.tsub_apply,Nat.sub_add_cancel (mask p)]
  have eq := congrArg (index S) split
  rw [indexAdd,d.mask_index] at eq
  have pos : 0 < d.multiplier := d.mask_index ▸ indexPos hs d.mask
  rw [← eq,Nat.mul_div_cancel _ pos]

variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}

theorem mixedOperatorTag
    (hs : PrimeSet S) (i : MixedCopy m) (a : S →₀ ℕ) (d : NearChoices S B)
    (present : ∀ p ∈ d.active, 0 < a p)
    (E : (e (.inl i.1)).Tag ≃ (S →₀ ℕ)) (R : RowRing S)
    (shape : ∀ n t, t ∈ (e (.inl i.1)).terms n ↔ (e (.inl i.1)).smooth t ≤ n)
    (data : ∀ t, (e (.inl i.1)).initial t = 1 ∧ (e (.inl i.1)).smooth t = index S (E t) ∧
      (e (.inl i.1)).scalar t = MvPowerSeries.coeff (E t) R)
    (cut : index S a ≤ N) :
    ∃ t : CopyTag (e := e) (N := N) (mixedLabel m i),
      copyDilation (mixedLabel m i) t = index S a/d.multiplier ∧
      copyScalar (mixedLabel m i) t = MvPowerSeries.coeff (a-d.mask) R := by
  let t := E.symm (a-d.mask)
  have read : (e (.inl i.1)).smooth t = index S a/d.multiplier := by
    rw [(data t).2.1,Equiv.apply_symm_apply,d.operator_index hs a present]
  have mem := (shape N t).mpr (read ▸ (Nat.div_le_self _ _).trans cut)
  refine ⟨⟨t,mem⟩,?_,?_⟩
  · have eq : (e (.inl i.1)).smooth t * (e (.inl i.1)).initial t = index S a/d.multiplier := by
      rw [(data t).1,mul_one,read]
    exact eq
  · have eq := (data t).2.2
    change (e (.inl i.1)).scalar t = _
    simpa only [t,Equiv.apply_symm_apply] using eq

theorem mixedOperatorDilationInj
    (hs : PrimeSet S) (i : MixedCopy m)
    (E : (e (.inl i.1)).Tag ≃ (S →₀ ℕ))
    (data : ∀ t, (e (.inl i.1)).initial t = 1 ∧ (e (.inl i.1)).smooth t = index S (E t)) :
    Function.Injective (copyDilation (e := e) (N := N) (mixedLabel m i)) := by
  intro t t' eq
  apply Subtype.ext
  apply E.injective
  apply indexInj hs
  have rearrange (v : CopyTag (e := e) (N := N) (mixedLabel m i)) :
      copyDilation (mixedLabel m i) v = index S (E v.val) := by
    have nr := data v.val
    exact (congrArg (fun z => (e (.inl i.1)).smooth v.val*z) nr.1).trans
      ((mul_one _).trans nr.2)
  exact (rearrange t).symm.trans (eq.trans (rearrange t'))

end ArticleI.Manuscript.WindowRawArrays
