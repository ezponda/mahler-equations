import ArticleOne.I4BaseJetClasses
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {f : Series}

def fullW (N : S → ℕ) (f : Series) (r : ℕ) (i : Grid N × Fin m) :=
  weighted r i.2.val (shifts N f i.1)

def includeRim (i : Rim N × Fin m) : Grid N × Fin m := (i.1.val,i.2)

theorem weightedPower (r j d : ℕ) :
    weighted r j ((Polynomial.X ^ d : Polynomial K) : Series) =
    ((Polynomial.C (mix r j d) * Polynomial.X ^ d : Polynomial K) : Series) := by
  ext n
  by_cases h : n = d <;> simp [weighted,Polynomial.coe_mul,PowerSeries.coeff_X_pow,h]

theorem fullSpan (hs : PrimeSet S) (hf : PascalOn (S := S) univ f)
    (N : S → ℕ) (m r : ℕ) :
    Submodule.span K (Set.range (cl ∘ rimW (m := m) N f r)) =
      Submodule.span K (Set.range (cl ∘ fullW (m := m) N f r)) := by
  let L := Submodule.span K (Set.range (cl ∘ rimW (m := m) N f r))
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨includeRim i,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,j⟩,rfl⟩
  apply gridInduction (fun b => cl (weighted r j.val (shifts N f b)) ∈ L) _ _ a
  · intro b h
    exact Submodule.subset_span ⟨(⟨b,h⟩,j),rfl⟩
  · intro b h ih
    rw [shiftRows hs hf b h,map_add,map_sum,map_add,map_sum,weightedPower]
    apply L.add_mem
    · have zero (p : Polynomial K) : cl (p : Series) = 0 :=
        (Submodule.Quotient.mk_eq_zero rational).mpr ⟨p,1,by simp [Represents]⟩
      rw [zero]; exact L.zero_mem
    · exact L.sum_mem (fun p _ => ih p)

def boxSize (N : S → ℕ) (m : ℕ) := ((∏ p, N p) - ∏ p, (N p - 1)) * m

theorem weightedRank (hs : PrimeSet S) (sn : S.Nonempty)
    (hf : PascalOn (S := S) univ f) (N : S → ℕ) (m r : ℕ) :
    classRank (fullW (m := m) N f r) = boxSize N m := by
  rw [classRank,← fullSpan hs hf N m r,finrank_span_eq_card (rimWeightedIndependent hs sn hf N m r),
    Fintype.card_prod,Fintype.card_fin,edgeCard]
  rfl

theorem functionalJets (hs : PrimeSet S) (sn : S.Nonempty)
    (hf : PascalOn (S := S) univ f) (N : S → ℕ) (m r : ℕ) :
    R1.functionalDegree (fullW (m := m) N f r) = (boxSize N m : Cardinal) ∧
    Function.Injective (functionEval (rimW (m := m) N f r)) := by
  constructor
  · rw [functional (f := fullW (m := m) N f r) hs (fun i => solution (purePolynomial hs (weightedPure hs hf i.1 i.2.val r))),
      weightedRank hs sn hf]
  · exact functionIndependentReciprocal (f := rimW (m := m) N f r) (Manuscript.reciprocalWithReleasedProvider S hs)
      (fun i => solution (purePolynomial hs (weightedPure hs hf i.1.val i.2.val r)))
      (rimWeightedIndependent hs sn hf N m r)
end I4Base
