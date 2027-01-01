import RayAnalytic

/-! A single number field contains the point, all system data and all
coefficients of the actual rational ray solution. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

theorem rayFiniteCoefficientField {J : Type} [Fintype J] (α : K)
    (x R : J → Series) (A : Matrix J J K)
    (rat : ∀ i, rationalCoefficients (x i)) (rhs : ∀ i, AllowedRHS (R i)) :
    ∃ L : IntermediateField ℚ K, FiniteDimensional ℚ L ∧ α ∈ L ∧
      (∀ i j, A i j ∈ L) ∧ (∀ i n, PowerSeries.coeff n (x i) ∈ L) ∧
      ∀ i, ∃ N D, Represents (R i) N D ∧ Cyclotomic D ∧
        (∀ n, N.coeff n ∈ L) ∧ (∀ n, D.coeff n ∈ L) := by
  have data (i : J) : ∃ N D, Represents (R i) N D ∧ Cyclotomic D := (rhs i).2
  choose N D rep poles using data
  let coefficients (P : Polynomial K) := P.support.image P.coeff
  let matrices := (univ : Finset (J × J)).image (fun i => A i.1 i.2)
  let polynomials := (univ : Finset J).biUnion fun i => coefficients (N i) ∪ coefficients (D i)
  let generators := insert α (matrices ∪ polynomials)
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ (↑generators : Set K)
  have incl (a : K) (h : a ∈ generators) : a ∈ L :=
    IntermediateField.subset_adjoin ℚ _ h
  have : Finite (↑(↑generators : Set K)) := Finite.of_fintype _
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have dim : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun a _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
  refine ⟨L, dim, incl α (mem_insert_self _ _), ?_, ?_, ?_⟩
  · intro i j
    exact incl _ (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩)))
  · intro i n
    obtain ⟨c, hc⟩ := rat i n
    exact hc.symm ▸ L.algebraMap_mem c
  · intro i
    have read (P : Polynomial K) (hP : coefficients P ⊆ polynomials) (n : ℕ) :
        P.coeff n ∈ L := by
      by_cases nz : n ∈ P.support
      · exact incl _ (mem_insert_of_mem (mem_union_right _
          (hP (mem_image.mpr ⟨n, nz, rfl⟩))))
      · rw [Polynomial.notMem_support_iff.mp nz]
        exact L.zero_mem
    exact ⟨N i, D i, rep i, poles i,
      read (N i) (fun _ h => mem_biUnion.mpr ⟨i, mem_univ i, mem_union_left _ h⟩),
      read (D i) (fun _ h => mem_biUnion.mpr ⟨i, mem_univ i, mem_union_right _ h⟩)⟩

/-- The constant in the orbit contraction is fixed by the prescribed
complex embedding. The same constant works for every iterate. -/
theorem rayLogNormOnOrbit (q : ℕ) (α : K) (inside : InDisc α) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
      Real.log ‖(embed α)^(q^t)‖ = -c * (q : ℝ)^t := by
  have pos : 0 < ‖embed α‖ := norm_pos_iff.mpr ((map_ne_zero embed).mpr inside.1)
  refine ⟨-Real.log ‖embed α‖, neg_pos.mpr (Real.log_neg pos inside.2), ?_⟩
  intro t
  rw [norm_pow, Real.log_pow, neg_neg, Nat.cast_pow, mul_comm]

end ArticleI.Manuscript
