import Core.Join194
noncomputable section
namespace II195
open II105 Finset MvPolynomial
open scoped Classical
variable {K E I J : Type} [Field K] [Field E] [Algebra K E]

def Peel (R : I → AffineRow K J) :=
  ∀ S : Finset I, S.Nonempty → ∃ i ∈ S, ∃ j, (R i).2 j ≠ 0 ∧
    ∀ a ∈ S, (R a).2 j ≠ 0 → a = i

theorem affine (R : I → AffineRow K J) (peel : Peel R) (v : J → E)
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
    by_contra hn
    let A := s.filter fun a => f a ≠ 0
    obtain ⟨z,hz,j,nz,u⟩ := peel (A.image Subtype.val)
      ⟨i.val,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hn⟩,rfl⟩⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    let c : cols := ⟨j,mem_biUnion.mpr ⟨a,mem_univ _,Finsupp.mem_support_iff.mpr nz⟩⟩
    have H := congrFun he c
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H
    rw [sum_eq_single_of_mem a (mem_filter.mp ha).1] at H
    · exact mul_ne_zero (mem_filter.mp ha).2 nz H
    intro k hk ne
    by_cases h : f k = 0
    · rw [h,zero_mul]
    apply mul_eq_zero_of_right
    by_contra h'
    exact ne (Subtype.ext (u k.val (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,h⟩,rfl⟩) h'))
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
end II195
