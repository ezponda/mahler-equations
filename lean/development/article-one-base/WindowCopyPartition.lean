import WindowOuterEquiv

/-! Split the copies of a mixed/ray monomial without identifying
repeated occurrences. The product over the ray copies is itself
the usual ray monomial, with coefficient one. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y : Type}
variable (m : (X ⊕ Y) →₀ ℕ)

abbrev MixedCopy : Type := Σ i : X, Fin (m (.inl i))
abbrev RayCopy : Type := Σ i : Y, Fin (m (.inr i))

instance mixedCopyFinite : Fintype (MixedCopy m) := by
  let s := m.support.preimage Sum.inl Sum.inl_injective.injOn
  have membership (a : MixedCopy m) : a ∈ s.sigma (fun i => (univ : Finset (Fin (m (.inl i))))) := by
    exact mem_sigma.mpr ⟨mem_preimage.mpr (Finsupp.mem_support_iff.mpr ((Nat.zero_le _).trans_lt a.2.isLt).ne'),mem_univ _⟩
  exact ⟨_,membership⟩

instance rayCopyFinite : Fintype (RayCopy m) := by
  let s := m.support.preimage Sum.inr Sum.inr_injective.injOn
  have membership (a : RayCopy m) : a ∈ s.sigma (fun i => (univ : Finset (Fin (m (.inr i))))) := by
    exact mem_sigma.mpr ⟨mem_preimage.mpr (Finsupp.mem_support_iff.mpr ((Nat.zero_le _).trans_lt a.2.isLt).ne'),mem_univ _⟩
  exact ⟨_,membership⟩

def mixedLabel (a : MixedCopy m) : copies m :=
  ⟨⟨.inl a.1,a.2⟩,mem_sigma.mpr ⟨Finsupp.mem_support_iff.mpr ((Nat.zero_le _).trans_lt a.2.isLt).ne',mem_univ _⟩⟩

def rayLabel (a : RayCopy m) : copies m :=
  ⟨⟨.inr a.1,a.2⟩,mem_sigma.mpr ⟨Finsupp.mem_support_iff.mpr ((Nat.zero_le _).trans_lt a.2.isLt).ne',mem_univ _⟩⟩

/-- All occurrence labels split into the mixed and ray labels with
their original copy indices. -/
def splitCopies : MixedCopy m ⊕ RayCopy m ≃ copies m where
  toFun := Sum.elim (mixedLabel m) (rayLabel m)
  invFun a := match a.val with
    | ⟨.inl i,j⟩ => .inl ⟨i,j⟩
    | ⟨.inr i,j⟩ => .inr ⟨i,j⟩
  left_inv := by
    rintro (⟨i,j⟩|⟨i,j⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    cases i <;> rfl

theorem sum_splitCopies {K : Type} [AddCommMonoid K] (f : copies m → K) :
    (∑ i, f i) = (∑ i : MixedCopy m, f (mixedLabel m i)) + ∑ j : RayCopy m, f (rayLabel m j) := by
  rw [← Equiv.sum_comp (splitCopies m) f,Fintype.sum_sum_type]
  rfl

theorem prod_splitCopies {K : Type} [CommMonoid K] (f : copies m → K) :
    (∏ i, f i) = (∏ i : MixedCopy m, f (mixedLabel m i)) * ∏ j : RayCopy m, f (rayLabel m j) := by
  rw [← Equiv.prod_comp (splitCopies m) f,Fintype.prod_sum_type]
  rfl

/-- The ray monomial records one factor for each ray copy. -/
def rayMonomial : MvPolynomial (X ⊕ Y) K :=
  ∏ j : RayCopy m, MvPolynomial.X (.inr j.1)

theorem rayMonomial_aeval (g : X ⊕ Y → Series) :
    MvPolynomial.aeval g (rayMonomial m) = ∏ j : RayCopy m, g (.inr j.1) := by
  rw [rayMonomial,map_prod]
  simp

end ArticleI.Manuscript.WindowRawArrays
