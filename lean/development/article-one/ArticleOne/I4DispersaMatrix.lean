import ArticleOne.I4DispersaBands
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
open MvPolynomial Matrix
variable {k ι J : Type} [Field k] [Fintype J] {N M H d : ℕ}

def column (v : Fin N → ι → k) (t : ℕ) (e : ι →₀ ℕ) :=
  aeval (truncG v) (monomial e (1 : k)) * Polynomial.X^t

def mat (M : ℕ) (v : Fin N → ι → k) (t : J → ℕ) (e : J → ι →₀ ℕ) :
    Matrix (Fin (M+1)) J k :=
  Matrix.of fun i j => (column v (t j) (e j)).coeff i.val

theorem decompose (v : Fin N → ι → k) (t : J → ℕ) (e : J → ι →₀ ℕ)
    (inj : Function.Injective fun j => (t j,e j))
    (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ d) (u : J → k) (ne : u ≠ 0) :
    ∃ (S : Finset Label) (F : Label → MvPolynomial ι k),
      S.Nonempty ∧ (∀ l ∈ S, (F l).IsHomogeneous l.2 ∧ F l ≠ 0 ∧ l.1 ≤ H ∧ l.2 ≤ d) ∧
      ∀ i : Fin (M+1), (mat M v t e *ᵥ u) i =
        (∑ l ∈ S, aeval (truncG v) (F l) * Polynomial.X^l.1).coeff i.val := by
  let T := univ.filter fun j => u j ≠ 0
  let f (j : J) : Label := (t j,(e j).degree)
  let S := T.image f
  let F (l : Label) := ∑ j ∈ T with f j = l, monomial (e j) (u j)
  have nt : T.Nonempty := by
    by_contra! h
    apply ne
    ext j
    by_contra nz
    have mem : j ∈ T := mem_filter.mpr ⟨mem_univ _,nz⟩
    simp [h] at mem
  refine ⟨S,F,nt.image _,?_,?_⟩
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    refine ⟨?_,?_,bounds j⟩
    · apply IsHomogeneous.sum
      intro i hi
      exact isHomogeneous_monomial _ (congrArg Prod.snd (mem_filter.mp hi).2)
    · intro z
      have hh := congrArg (fun P : MvPolynomial ι k => P.coeff (e j)) z
      simp only [F,coeff_sum] at hh
      rw [sum_eq_single_of_mem j (show j ∈ T.filter (fun i => f i = f j) from mem_filter.mpr ⟨hj,rfl⟩)] at hh
      · exact (mem_filter.mp hj).2 (by simpa using hh)
      · intro i hi diff
        have en : e i ≠ e j := fun h => diff (inj (Prod.ext (congrArg (fun l : Label => l.1)
          (mem_filter.mp hi).2) h))
        simp [coeff_monomial,en]
  · have eq : (∑ l ∈ S, aeval (truncG v) (F l) * Polynomial.X^l.1) =
        ∑ j, Polynomial.C (u j) * column v (t j) (e j) := by
      calc
        _ = ∑ l ∈ S, ∑ j ∈ T with f j = l, Polynomial.C (u j) * column v (t j) (e j) := by
          apply sum_congr rfl
          intro l _
          unfold F
          rw [map_sum,sum_mul]
          apply sum_congr rfl
          intro j hj
          rw [← (mem_filter.mp hj).2]
          simp [column,monomial_eq,f,Polynomial.algebraMap_eq,mul_assoc]
        _ = ∑ j ∈ T, Polynomial.C (u j) * column v (t j) (e j) :=
          sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _
        _ = _ := by
          apply sum_subset (filter_subset _ _)
          intro j hj hn
          have z : u j = 0 := by simpa [T] using hn
          simp [z]
    intro i
    rw [eq,Polynomial.finsetSum_coeff]
    simp [mat,mulVec,dotProduct,mul_comm]
end I4Dispersa
