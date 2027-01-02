import CandidateI.InfinitePrimes.Counts
import CandidateI.Values.ConjectureBound

/-! Block diagonal symbols in the two different summands of Section 2. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open _root_.ArticleI _root_.ArticleI.Manuscript I4Base I4Base.Valuation I4Base.Operators
open CandidateI.Opening CandidateI.SmoothLambert MvPolynomial
open scoped Classical

variable {U : Alphabet} {I : Type} [Fintype I]

/-- The valuation weights of Corollary 1.2 on a common alphabet. -/
theorem weights_for (hs : PrimeSet U) (A : I → Finset ℕ) (sub : ∀ i, A i ⊆ U)
    (ne : ∀ i, (A i).Nonempty) (inj : Function.Injective A) :
    ∃ W : I → MvPolynomial U K, (∀ i, series true (A i) = valuationSeries (W i)) ∧
      LinearIndependent K (cl ∘ valuationSeries ∘ W) := by
  let D (i : I) := (A i).subtype (· ∈ U)
  have mem (i : I) (p : U) : p ∈ D i ↔ p.val ∈ A i := Finset.mem_subtype
  have dinj : Function.Injective D := by
    intro i j e
    refine inj (Finset.ext fun p => ⟨fun h => ?_, fun h => ?_⟩)
    · exact (mem j ⟨p, sub i h⟩).mp (e ▸ (mem i ⟨p, sub i h⟩).mpr h)
    · exact (mem i ⟨p, sub j h⟩).mp (e.symm ▸ (mem j ⟨p, sub j h⟩).mpr h)
  have dne (i : I) : (D i).Nonempty := by
    obtain ⟨p,hp⟩ := ne i
    exact ⟨⟨p,sub i hp⟩,(mem i _).mpr hp⟩
  refine ⟨fun i => weight (D i), fun i => ?_,
    CandidateI.SmoothLambert.weightClasses hs D dinj dne⟩
  ext1 n
  rw [series_T,coeff_divisorSeries_finset _ (fun p hp => hs p (sub i hp)),Valuation.valuationSeries,
    PowerSeries.coeff_mk]
  simp only [CandidateI.SmoothLambert.weight,map_prod,map_add,map_one,eval_X]
  unfold D
  rw [Finset.prod_subtype_eq_prod_filter (fun q : ℕ => 1 + (n.factorization q : K)),
    Finset.filter_true_of_mem fun p hp => sub i hp]

private theorem weight_independent (hs : PrimeSet U) (W : I → MvPolynomial U K)
    (li : LinearIndependent K (cl ∘ valuationSeries ∘ W)) :
    IndependentSymbols (fun i => valuationSymbol (W i)) := by
  intro c Q e
  have mem : valuationSymbol (∑ i, c i • W i) ∈ polynomialRows U := by
    rw [map_sum]
    simp only [map_smul]
    exact mem_polynomialRows.mpr ⟨Q,e.symm⟩
  obtain ⟨d,hd⟩ := (valuationSymbol_polynomial _).mp mem
  have van : valuationClassMap (∑ i, c i • W i) = 0 := by
    rw [hd]
    change cl (valuationSeries (C d : MvPolynomial U K)) = 0
    exact (Submodule.Quotient.mk_eq_zero rational).mpr ((valuationRational hs _).mpr ⟨d,rfl⟩)
  rw [map_sum] at van
  simp only [map_smul] at van
  exact Fintype.linearIndependent_iff.mp li c van

def label : Bool → Option Label
  | false => none
  | true => some SeedBox.conductorOne

def labels : Labels := Finset.univ.image label
def column (b : Bool) : labels := ⟨label b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩

theorem seeds :
    basisSeed (column false).val = (PowerSeries.X : Series) ∧
    basisSeed (column true).val = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹ := by
  refine ⟨SeedBox.impulseSeed_eq_X, ?_⟩
  rw [← unitSeries_eq]
  ext1 n
  rw [unitSeries,PowerSeries.coeff_mk]
  exact SeedBox.conductorOneSeed n

def paired (R : Bool → I → RowRing U) (i : Bool × I) (j : labels) : RowRing U :=
  if j = column i.1 then R i.1 i.2 else 0

omit [Fintype I] in
theorem paired_action (hs : PrimeSet U) (R : Bool → I → RowRing U) (i : Bool × I) :
    action hs (paired R i) = operateRow hs (R i.1 i.2) (basisSeed (label i.1)) := by
  rw [action, Finset.sum_eq_single (column i.1)]
  · rw [paired,ite_eq_left rfl]
    rfl
  · intro j _ hj
    rw [paired,ite_eq_right hj]
    exact map_zero (operatorSeries hs (basisSeed j.val))
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem paired_rank (R : Bool → I → RowRing U) (ind : ∀ b, IndependentSymbols (R b)) :
    Operators.classRank (paired R) = Fintype.card (Bool × I) := by
  apply finrank_span_eq_card
  refine Fintype.linearIndependent_iff.mpr fun c van i => ?_
  have h (b : Bool) : (polynomialRows U).mkQ (∑ j, c (b,j) • R b j) = 0 := by
    have eq := congrFun van (column b)
    have diff : column false ≠ column true := fun e => by
      have he : (none : Option Label) = some SeedBox.conductorOne := congrArg Subtype.val e
      contradiction
    cases b <;> simpa [symbolClass,paired,Fintype.sum_prod_type,Finset.sum_apply,
      diff,diff.symm] using eq
  obtain ⟨Q,e⟩ := mem_polynomialRows.mp ((Submodule.Quotient.mk_eq_zero _).mp (h i.1))
  exact ind i.1 (fun j => c (i.1,j)) Q e.symm i.2

/-- All rows for both families, with no restriction on overlap of prime sets. -/
theorem full_rank (hs : PrimeSet U) (A : I → Finset ℕ) (sub : ∀ i, A i ⊆ U)
    (ne : ∀ i, (A i).Nonempty) (inj : Function.Injective A) :
    ∃ B : Bool × I → labels → RowRing U, (∀ i j, RegularOperator U (B i j)) ∧
      (∀ i, series i.1 (A i.2) = action hs (B i)) ∧
      Operators.classRank B = Fintype.card (Bool × I) := by
  obtain ⟨G,reg,ind,eq⟩ := ordered_symbols hs A sub ne inj
  obtain ⟨W,teq,li⟩ := weights_for hs A sub ne inj
  let R : Bool → I → RowRing U := fun b i => if b then valuationSymbol (W i) else G i
  have ri : ∀ b, IndependentSymbols (R b) := by
    rintro (_|_)
    · exact ind
    · exact weight_independent hs W li
  refine ⟨paired R,fun i j => ?_, fun i => ?_,paired_rank R ri⟩
  · unfold paired
    split
    · unfold R
      split
      · exact valuationSymbol_regular _
      · exact reg _
    · exact ⟨0,1,by simp,by simp⟩
  · rw [paired_action]
    rcases i with ⟨_|_,i⟩
    · change series false (A i) = operateRow hs (G i) (basisSeed none)
      rw [finite_G (fun p hp => hs p (sub i hp)),eq,SeedBox.impulseSeed_eq_X]
    · exact (teq i).trans (valuationSeries_action hs _)

end CandidateI.InfinitePrimes
