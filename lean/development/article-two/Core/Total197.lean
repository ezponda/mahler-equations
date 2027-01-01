import Core.Defect197
noncomputable section
namespace II197
open II105 Finset MvPolynomial
open scoped Classical
variable {K E I J : Type} [Field K] [Field E] [Algebra K E]

theorem affine (R : I → AffineRow K J) (li : LinearIndependent K (fun i => (R i).2)) (v : J → E)
    (ai : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => rowValue (R i) v) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let _ := ht.fintype
  let cols := univ.biUnion (fun i : t => (R i.val).2.support)
  let M : Matrix t cols K := Matrix.of fun i j => (R i.val).2 j.val
  let b (i : t) := (R i.val).1
  have rank : M.rank = Fintype.card t := by
    apply LinearIndependent.rank_matrix
    rw [linearIndependent_iff']
    intro s f he i hi
    have L := li.comp (fun i : t => i.val) Subtype.val_injective
    have H : ∑ j ∈ s, f j • (R j.val).2 = 0 := by
      ext k
      simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply]
      by_cases h : k ∈ cols
      · have a := congrFun he (⟨k,h⟩ : cols)
        simpa [M] using a
      apply Finset.sum_eq_zero
      intro j _
      have off : (R j.val).2 k = 0 := by
        by_contra nz
        exact h (mem_biUnion.mpr ⟨j,mem_univ _,Finsupp.mem_support_iff.mpr nz⟩)
      rw [off,mul_zero]
    exact (linearIndependent_iff'.mp L) s f H i hi
  let w (j : cols) := v j.val
  have ind : AlgebraicIndependent K w := ai.comp _ Subtype.val_injective
  have H : (aeval w).comp (aeval (linearForm M b)) =
      (aeval (fun i : t => rowValue (R i.val) v) : MvPolynomial t K →ₐ[K] E) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,linearForm,map_add,map_sum,map_mul,aeval_C,
      rowValue,Finsupp.sum,b,M,Matrix.of_apply,w]
    congr 1
    let f (j : J) := algebraMap K E ((R i.val).2 j) * v j
    change (∑ x : cols, f x.val) = ∑ x ∈ (R i.val).2.support, f x
    rw [Finset.sum_coe_sort cols f]
    symm
    apply Finset.sum_subset (subset_biUnion_of_mem (fun j : t => (R j.val).2.support) (mem_univ i))
    intro j _ hj
    simp [f,Finsupp.notMem_support_iff.mp hj]
  rw [algebraicIndependent_iff]
  intro P van
  apply (affinePreservesDegree M b rank P).2.mp
  apply (algebraicIndependent_iff.mp ind)
  exact (DFunLike.congr_fun H P).trans van

open Finsupp LinearMap
def mat (R : I → AffineRow K I) := linearCombination K (fun i => (R i).2)

theorem product (s : ℕ → I → AffineRow K I) (h : ℕ) :
    mat (fun i => advance s 0 i (h+1)) =
      (mat (s h)).comp (mat (fun i => advance s 0 i h)) := by
  apply Finsupp.lhom_ext'
  intro i
  ext a
  simp [mat,advance,substitute,linearCombination_apply,Finsupp.sum,Prod.snd_sum]

theorem single {O : Type} [LinearOrder O] (R : I → AffineRow K I)
    (B : Finset I) (score : I → O) (pivot : I → I)
    (diag : ∀ i ∉ B, (R i).2 (pivot i) ≠ 0)
    (other : ∀ i ∉ B, ∀ j ∉ B, j ≠ i → (R j).2 (pivot i) ≠ 0 → score i < score j) :
    Module.rank K (ker (mat R)) ≤ B.card := by
  let D := ker (mat R)
  let L : D →ₗ[K] (B → K) := LinearMap.pi fun i => (Finsupp.lapply i.val).comp D.subtype
  have inj : Function.Injective L := by
    suffices Z : ∀ x : D, L x = 0 → x = 0 by
      intro x y he
      exact sub_eq_zero.mp (Z (x-y) (by
        funext i
        change (x.val - y.val) i.val = 0
        rw [Finsupp.sub_apply,sub_eq_zero]
        exact congrFun he i))
    intro x h
    have off (i) (hi : i ∈ x.val.support) : i ∉ B := fun hb =>
      Finsupp.mem_support_iff.mp hi (congrFun h (⟨i,hb⟩ : B))
    apply Subtype.ext
    change x.val = 0
    by_contra ne
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image _ score (Finsupp.support_nonempty_iff.mpr ne)
    have E : mat R x.val = 0 := x.property
    have H := DFunLike.congr_fun E (pivot i)
    simp only [mat,linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply,
      Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply] at H
    rw [Finset.sum_eq_single_of_mem i hi] at H
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) (diag i (off i hi)) H
    intro j hj ne
    have Z : (R j).2 (pivot i) = 0 := by
      by_contra nz
      exact (top j hj).not_gt (other i (off i hi) j (off j hj) ne nz)
    rw [Z,mul_zero]
  simpa using L.rank_le_of_injective inj
end II197
