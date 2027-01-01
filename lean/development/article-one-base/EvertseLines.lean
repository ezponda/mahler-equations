import EvertseSubspace
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Termination of the subspace argument on rational lines and the
resulting three-label case of the arithmetic input to A.2. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

/-- Two proportional primitive integer tuples with nonzero entries
differ by a common sign. -/
theorem primitiveProportionalSigns {I : Type} (z w : I → ℤ)
    (wnz : ∀ i, w i ≠ 0)
    (primZ : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1)
    (primW : ∀ k : ℕ, (∀ i, k ∣ (w i).natAbs) → k = 1)
    (c : ℚ) (read : ∀ i, c * (w i : ℚ) = (z i : ℚ)) :
    z = w ∨ z = -w := by
  have den : c.den = 1 := by
    apply primW
    intro i
    have eq : c = Rat.divInt (z i) (w i) := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast wnz i : (w i : ℚ) ≠ 0)]
      exact read i
    have divides : (c.den : ℤ) ∣ w i := by
      rw [eq]
      exact Rat.den_dvd _ _
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr divides)
  have scalar : (c.num : ℚ) = c := Rat.coe_int_num_of_den_eq_one den
  have eq (i : I) : z i = c.num * w i := by
    have e := read i
    rw [← scalar] at e
    exact_mod_cast e.symm
  have abs : c.num.natAbs = 1 := by
    apply primZ
    intro i
    rw [eq, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have sgn : c.num = 1 ∨ c.num = -1 := by omega
  rcases sgn with one|neg_one
  · left
    funext i
    rw [eq,one,one_mul]
  · right
    funext i
    rw [eq,neg_one,neg_one_mul]
    rfl

/-- A rational subspace of dimension at most one contains at most one
pair of primitive zero-sum tuples, up to common sign. -/
theorem primitiveZeroSumOnLine {n : ℕ} (hn : 0 < n)
    (W : Submodule ℚ (Fin n → ℚ)) (dim : Module.finrank ℚ W ≤ 1) :
    {z : Fin (n+1) → ℤ | (∀ i, z i ≠ 0) ∧ (∑ i, z i = 0) ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      (fun j : Fin n => (z j.castSucc : ℚ)) ∈ W}.Finite := by
  classical
  let Z := {z : Fin (n+1) → ℤ | (∀ i, z i ≠ 0) ∧ (∑ i, z i = 0) ∧
    (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
    (fun j : Fin n => (z j.castSucc : ℚ)) ∈ W}
  change Z.Finite
  by_cases empty : Z = ∅
  · rw [empty]
    exact Set.finite_empty
  obtain ⟨w,hw⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let wref (j : Fin n) := (w j.castSucc : ℚ)
  have wrefNZ : wref ≠ 0 := by
    intro zero
    let j : Fin n := ⟨0,hn⟩
    have eq : (w j.castSucc : ℚ) = 0 := congrFun zero j
    exact hw.1 j.castSucc (by exact_mod_cast eq)
  have span : Submodule.span ℚ {wref} = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw.2.2.2)
    · simpa only [finrank_span_singleton wrefNZ] using dim
  have signPair : ({w,-w} : Set (Fin (n+1) → ℤ)).Finite := (Set.finite_singleton _).insert _
  apply signPair.subset
  intro z hz
  have refmem := hz.2.2.2
  rw [← span] at refmem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp refmem
  let lift (y : Fin (n+1) → ℤ) (hy : ∑ i, y i = 0) : zeroSumTuples n :=
    ⟨fun i => (y i : ℚ), by change (∑ i, (y i : ℚ)) = 0; exact_mod_cast hy⟩
  have full : c • lift w hw.2.1 = lift z hz.2.1 := by
    apply (readZeroSum (Fin.last n)).injective
    rw [map_smul]
    funext i
    simpa [readZeroSum, lift, wref] using congrFun hc i
  have coeff (i : Fin (n+1)) : c * (w i : ℚ) = (z i : ℚ) :=
    congrArg (fun v : zeroSumTuples n => v.val i) full
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    primitiveProportionalSigns z w hw.1 hz.2.2.1 hw.2.2.1 c coeff

/-- Nonzero integer tuples of height at most one lie in a finite sign
cube. This also covers the strictness boundary of the local inequality. -/
theorem primitiveHeightOneFinite {I : Type} [Fintype I] :
    {z : I → ℤ | (∀ i, z i ≠ 0) ∧ minimalTupleHeight z ≤ 1}.Finite := by
  classical
  let row (b : I → Bool) (i : I) : ℤ := if b i then 1 else -1
  apply (Set.finite_range row).subset
  intro z hz
  refine ⟨fun i => decide (z i = 1),?_⟩
  funext i
  have upper : (z i).natAbs ≤ 1 := (le_sup (s := univ) (f := fun i => (z i).natAbs) (mem_univ i)).trans hz.2
  have nz := hz.1 i
  have signs : z i = 1 ∨ z i = -1 := by omega
  rcases signs with one|neg_one
  · simp [row,one]
  · simp [row,neg_one]

/-- At three labels the first subspace covering already terminates:
proper subspaces of the two-dimensional chart have dimension at most
one, and each carries at most one projective primitive tuple. -/
theorem primitiveBandFiniteness_three (subspace : RationalPadicSubspaceTheorem)
    (S : Alphabet) (hs : PrimeSet S) :
    PrimitiveBandFiniteness S (Fin 3) := by
  classical
  intro θ _ θlt
  obtain ⟨W,proper,cover⟩ := primitiveTuplesSubspaceCover subspace (n := 2) (by decide) S hs θ θlt
  let lineSet (U : Submodule ℚ (Fin 2 → ℚ)) :=
    {z : Fin 3 → ℤ | (∀ i, z i ≠ 0) ∧ (∑ i, z i = 0) ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      (fun j : Fin 2 => (z j.castSucc : ℚ)) ∈ U}
  have each (U : Submodule ℚ (Fin 2 → ℚ)) (hU : U ∈ W) : (lineSet U).Finite := by
    have lt : U < ⊤ := lt_top_iff_ne_top.mpr (proper U hU)
    have dim := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
    exact primitiveZeroSumOnLine (by decide) U (by omega)
  have lines : (⋃ U ∈ (W : Set (Submodule ℚ (Fin 2 → ℚ))), lineSet U).Finite :=
    W.finite_toSet.biUnion' each
  apply (primitiveHeightOneFinite.union lines).subset
  intro z hz
  by_cases size : 1 < minimalTupleHeight z
  · have zero := hz.2.1.2.1
    obtain ⟨U,hU,inside⟩ := cover z hz.1 zero hz.2.2.1 size hz.2.2.2
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨U,hU,hz.1,zero,hz.2.2.1,inside⟩)
  · exact Or.inl ⟨hz.1,le_of_not_gt size⟩

end ArticleI.Manuscript
