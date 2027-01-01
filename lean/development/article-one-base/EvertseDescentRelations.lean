import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Powerset

/-! The finite linear data for descending on an exceptional subspace. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

/-- On a proper rational subspace, a fixed integer multiple of the
total can be written with at least one coordinate omitted. -/
theorem subspaceTotalRelation {I : Type} [Fintype I] (W : Submodule ℚ (I → ℚ))
    (proper : W ≠ ⊤) :
    ∃ (d : ℕ) (u : I → ℤ), 0 < d ∧ (∃ i, u i = 0) ∧
      ∀ x : I → ℤ, (fun i => (x i : ℚ)) ∈ W →
        (d : ℤ)*(∑ i, x i) = ∑ i, u i*x i := by
  classical
  obtain ⟨f,nz,ker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
  let b := Pi.basisFun ℚ I
  let row (i : I) := f (b i)
  have read (x : I → ℚ) : f x = ∑ i, x i * row i := by
    conv_lhs => rw [← b.sum_repr x]
    simp [b,row,Pi.basisFun_repr,smul_eq_mul]
  have existsEntry : ∃ i, row i ≠ 0 := by
    by_contra! zero
    apply nz
    apply LinearMap.ext
    intro x
    rw [read]
    simp [zero]
  obtain ⟨j,hj⟩ := existsEntry
  let c (i : I) := 1 - row i / row j
  have omitted : c j = 0 := by simp [c,div_self hj]
  have write (x : I → ℚ) (hx : x ∈ W) : (∑ i, x i) = ∑ i, c i * x i := by
    have z : f x = 0 := ker hx
    rw [read] at z
    simp only [c,sub_mul,one_mul,sum_sub_distrib]
    have zero : ∑ i, (row i/row j)*x i = 0 := by
      calc
        _ = ∑ i, (x i*row i)/row j := sum_congr rfl fun i _ => by ring
        _ = 0 := by simp only [div_eq_mul_inv,← sum_mul,z,zero_mul]
    rw [zero,sub_zero]
  let d := ∏ i, (c i).den
  have dp : 0 < d := prod_pos fun i _ => (c i).pos
  have scaled (i : I) : ∃ a : ℤ, (a : ℚ) = (d : ℚ)*c i := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun i => (c i).den) (mem_univ i)
    refine ⟨(k : ℤ)*(c i).num,?_⟩
    have den : ((c i).den : ℚ) ≠ 0 := by exact_mod_cast (c i).pos.ne'
    calc
      _ = (k : ℚ) * (c i).num := by push_cast; rfl
      _ = (((c i).den : ℚ)*(k : ℚ))*((c i).num / (c i).den) := by
        field_simp
      _ = (d : ℚ)*c i := by rw [← Nat.cast_mul,← hk,Rat.num_div_den]
  choose u hu using scaled
  refine ⟨d,u,dp,⟨j,?_⟩,?_⟩
  · have eq := hu j
    rw [omitted,mul_zero] at eq
    exact_mod_cast eq
  · intro x hx
    have h := write (fun i => (x i : ℚ)) hx
    have q : (d : ℚ)*(∑ i, (x i : ℚ)) = ∑ i, (u i : ℚ)*(x i : ℚ) := by
      conv_lhs => rw [h,mul_sum]
      simp_rw [hu,mul_assoc]
    exact_mod_cast q

/-- Delete zero subsums from a finite sum with nonzero total. The
surviving labels have the same total, no nonempty zero subsum, and lie
in the fixed starting set. -/
theorem trimZeroSubsums {I : Type} {G : Type} [AddCommGroup G]
    (x : I → G) (A : Finset I) (hn : ∑ i ∈ A, x i ≠ 0) :
    ∃ B ⊆ A, B.Nonempty ∧ (∑ i ∈ B, x i) = (∑ i ∈ A, x i) ∧
      ∀ D ⊆ B, D.Nonempty → ∑ i ∈ D, x i ≠ 0 := by
  classical
  let admissible := A.powerset.filter (fun B => (∑ i ∈ B, x i) = ∑ i ∈ A, x i)
  have start : A ∈ admissible := mem_filter.mpr ⟨mem_powerset.mpr subset_rfl,rfl⟩
  obtain ⟨B,hB,minimal⟩ := exists_min_image admissible Finset.card (⟨A,start⟩ : admissible.Nonempty)
  have inA := mem_powerset.mp (mem_filter.mp hB).1
  have eq := (mem_filter.mp hB).2
  have hnB : B.Nonempty := by
    by_contra! empty
    apply hn
    rw [← eq,empty,sum_empty]
  refine ⟨B,inA,hnB,eq,?_⟩
  intro D hD hne dz
  have remain : B \ D ∈ admissible := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (sdiff_subset.trans inA),?_⟩
    have hsum := sum_sdiff (f := x) hD
    simpa [dz,eq] using hsum
  have strict : B \ D ⊂ B := by
    obtain ⟨j,hj⟩ := hne
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro same
    have member : j ∈ B \ D := same.symm ▸ hD hj
    exact (mem_sdiff.mp member).2 hj
  exact (not_lt_of_ge (minimal _ remain)) (card_lt_card strict)

end ArticleI.Manuscript
