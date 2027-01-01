import Core.Statements
import Mathlib.Algebra.MvPolynomial.Degrees
import Core.MahlerII.Spec.Affine

noncomputable section
namespace II105
open MvPolynomial Finset
open scoped Classical Matrix

variable {K I J : Type*} [Field K]

theorem degree_le_of_linear_images (p : MvPolynomial I K) (f : I → MvPolynomial J K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) : (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  exact (sum_le_sum fun i _ =>
    (totalDegree_pow (f i) (v i)).trans ((Nat.mul_le_mul_left _ (hf i)).trans_eq (Nat.mul_one _))).trans
      (le_totalDegree hv)

def linearForm [Fintype J] (M : Matrix I J K) (b : I → K) (i : I) : MvPolynomial J K :=
  C (b i) + ∑ j, C (M i j) * X j

theorem formDegree [Fintype J] (M : Matrix I J K) (b : I → K) (i : I) :
    (linearForm M b i).totalDegree ≤ 1 := by
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · simp
  · apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul ..).trans (by simp)

theorem affineSection [Fintype I] [Fintype J] (M : Matrix I J K) (b : I → K)
    (rk : M.rank = Fintype.card I) :
    ∃ (R : Matrix J I K) (c : J → K),
      (aeval (linearForm R c)).comp (aeval (linearForm M b)) = AlgHom.id K _ := by
  have hsurj : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact rk
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective M.mulVecLin hsurj
  let R : Matrix J I K := LinearMap.toMatrix' g
  have hMR : M*R = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
  let c : J → K := fun j => -∑ k, R j k * b k
  refine ⟨R,c,?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,aeval_X,linearForm,map_add,map_sum,map_mul,aeval_C,
    AlgHom.id_apply,MvPolynomial.algebraMap_eq]
  have sub (j : J) : C (c j) + ∑ k, C (R j k)*X k =
      ∑ k, C (R j k)*(X k-C (b k)) := by
    simp [c,mul_sub,sum_sub_distrib,map_mul]
    ring
  simp only [sub]
  have rearrange : ∑ j, C (M i j) * ∑ k, C (R j k) * (X k - C (b k)) =
      ∑ k, C ((M*R) i k) * (X k-C (b k) : MvPolynomial I K) := by
    simp only [mul_sum, Matrix.mul_apply,map_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  rw [rearrange,hMR]
  simp [Matrix.one_apply,apply_ite C,ite_mul]

theorem affinePreservesDegree [Fintype I] [Fintype J] (M : Matrix I J K) (b : I → K)
    (rk : M.rank = Fintype.card I) (p : MvPolynomial I K) :
    (aeval (linearForm M b) p).totalDegree = p.totalDegree ∧
    (aeval (linearForm M b) p = 0 ↔ p = 0) := by
  obtain ⟨R,c,he⟩ := affineSection M b rk
  have h : aeval (linearForm R c) (aeval (linearForm M b) p) = p :=
    DFunLike.congr_fun he p
  refine ⟨le_antisymm (degree_le_of_linear_images _ _ (formDegree M b)) ?_,?_⟩
  · have := degree_le_of_linear_images (aeval (linearForm M b) p) _ (formDegree R c)
    rwa [h] at this
  · constructor
    · intro hz
      rwa [hz,map_zero,eq_comm] at h
    · rintro rfl
      simp

end II105
