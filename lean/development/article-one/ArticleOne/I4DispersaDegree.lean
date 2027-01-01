import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaUniformJ
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open MvPolynomial
open scoped Classical
variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

theorem degreeSum {α : Type} (s : Finset α) (f : α → MvPolynomial ι K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem degreeProd {α : Type} (s : Finset α) (f : α → MvPolynomial ι K) (n : α → ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem degreeEval (f : ι → MvPolynomial κ K) (h : ∀ i, (f i).totalDegree ≤ 1)
    (A : MvPolynomial ι K) : (aeval f A).totalDegree ≤ A.totalDegree := by
  conv_lhs => rw [A.as_sum,map_sum]
  apply degreeSum
  intro t ht
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  apply (totalDegree_mul _ _).trans
  simp only [aeval_C,MvPolynomial.algebraMap_eq,totalDegree_C,zero_add]
  apply le_trans _ (le_totalDegree ht)
  unfold Finsupp.sum
  apply degreeProd
  intro i _
  rw [map_pow,aeval_X]
  apply (totalDegree_pow _ _).trans
  simpa [mul_comm] using Nat.mul_le_mul_right (t i) (h i)

def linearForm (v : ι → K) : MvPolynomial ι K := ∑ i, C (v i)*X i
def affineVars (τ : ι → K) (J : ι → κ → K) (i : ι) := C (τ i) + linearForm (J i)

theorem degForm (v : ι → K) : (linearForm v).totalDegree ≤ 1 := by
  apply degreeSum
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

theorem degAffine (τ : ι → K) (J : ι → κ → K) (i : ι) :
    (affineVars τ J i).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (by simp [degForm])

theorem dualRows (J : ι → κ → K) (li : LinearIndependent K J) :
    ∃ B : κ → ι → K, ∀ i j, ∑ r, J i r * B r j = if i = j then 1 else 0 := by
  let f : (ι → K) →ₗ[K] (κ → K) := ∑ i, (LinearMap.proj i : (ι → K) →ₗ[K] K).smulRight (J i)
  have app (x) : f x = ∑ i, x i • J i := by simp [f,LinearMap.sum_apply]
  have ker : f.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    rw [app] at h
    exact funext (Fintype.linearIndependent_iff.mp li x h)
  obtain ⟨g,e⟩ := f.exists_leftInverse_of_injective ker
  refine ⟨fun r => g (Pi.single r 1),fun i j => ?_⟩
  have inv : g (J i) = Pi.single i 1 := by
    have eq : f (Pi.single i 1) = J i := by simp [app,Pi.single_apply,ite_smul]
    rw [← eq,← LinearMap.comp_apply,e]
    rfl
  have sum : ∑ r, J i r • Pi.single r (1:K) = J i := by
    ext r
    simp [Finset.sum_apply,Pi.single_apply]
  have v := congrArg g sum
  rw [map_sum,inv] at v
  simpa [Finset.sum_apply,Pi.single_apply,eq_comm] using congrFun v j
theorem affineDegree (τ : ι → K) (J : ι → κ → K) (li : LinearIndependent K J)
    (A : MvPolynomial ι K) :
    (aeval (affineVars τ J) A).totalDegree = A.totalDegree ∧
    (A ≠ 0 → aeval (affineVars τ J) A ≠ 0) := by
  obtain ⟨B,hb⟩ := dualRows J li
  let f (r : κ) := ∑ j, C (B r j) * (X j - C (τ j))
  have small (r) : (f r).totalDegree ≤ 1 := by
    apply degreeSum
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  have inv : (aeval f).comp (aeval (affineVars τ J)) = AlgHom.id K (MvPolynomial ι K) := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X,affineVars,linearForm,map_add,map_sum,map_mul,
      aeval_C,MvPolynomial.algebraMap_eq,AlgHom.id_apply]
    unfold f
    simp only [Finset.mul_sum,← mul_assoc,← map_mul]
    rw [sum_comm]
    simp_rw [← Finset.sum_mul,← map_sum,hb]
    simp [ite_mul]
  have e : aeval f (aeval (affineVars τ J) A) = A := DFunLike.congr_fun inv A
  refine ⟨le_antisymm (degreeEval _ (degAffine τ J) A) ?_,?_⟩
  · have h := degreeEval f small (aeval (affineVars τ J) A)
    rwa [e] at h
  · intro hn z
    rw [z,map_zero] at e
    exact hn e.symm
def transformed (q : ℕ) (u : ℕ) (τ : ι → K) (J : ι → κ → K)
    (A : MvPolynomial ι K) := C ((q:K)^u) * aeval (affineVars τ J) A

theorem transformedDegree [CharZero K] (q u : ℕ) (hq : 0 < q)
    (τ : ι → K) (J : ι → κ → K) (li : LinearIndependent K J)
    (A : MvPolynomial ι K) (nz : A ≠ 0) :
    (transformed q u τ J A).totalDegree = A.totalDegree ∧ transformed q u τ J A ≠ 0 := by
  obtain ⟨de,ne⟩ := affineDegree τ J li A
  have n : (C ((q:K)^u) : MvPolynomial κ K) ≠ 0 :=
    (map_ne_zero_iff _ (C_injective κ K)).mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne'))
  exact ⟨by rw [transformed,totalDegree_mul_of_isDomain n (ne nz),totalDegree_C,zero_add,de],
    mul_ne_zero n (ne nz)⟩
end I4Dispersa
