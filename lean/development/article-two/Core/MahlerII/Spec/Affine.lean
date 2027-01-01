/-
Lemma 4.4 `main:affine` (specialization.tex 180–196), core part.

Formalized: if `ξ` is algebraically independent over `E` and `M` has full row rank, then the
affine images `u = b + M ξ` are algebraically independent over `E`; and every `λ` with
`λ M = 0` gives the affine relation `λ (u − b) = 0`.

Faithfulness. The paper has `M` over a subfield `K ⊆ E` and states `trdeg_E E(u) = rank_K M`
and that these relations generate the ideal. Here `M` is over `E` (the paper's case after
base change, since rank does not change under field extension — not formalized), full row
rank is the hypothesis `M.rank = m`, and the general-rank formula and the generation of the
ideal are NOT formalized.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.Basic

namespace MahlerII.Spec

open MvPolynomial

variable {E L : Type*} [Field E] [CommRing L] [Algebra E L]

/-- **Lemma 4.4 (full-row-rank case).** -/
theorem affine_algebraicIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ξ : Fin N → L) (hξ : AlgebraicIndependent E ξ)
    (M : Matrix ι (Fin N) E) (b : ι → E) (hM : M.rank = Fintype.card ι) :
    AlgebraicIndependent E
      (fun i => algebraMap E L (b i) + ∑ j, algebraMap E L (M i j) * ξ j) := by
  classical
  -- full row rank ⇒ `M` has a right inverse `R`
  have hsurj : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hM
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective M.mulVecLin hsurj
  set R : Matrix (Fin N) ι E := LinearMap.toMatrix' g
  have hMR : M * R = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
  -- the affine forms and the inverse substitution
  set ℓ : ι → MvPolynomial (Fin N) E := fun i => C (b i) + ∑ j, C (M i j) * X j
  set ψ : MvPolynomial ι E →ₐ[E] MvPolynomial (Fin N) E := aeval ℓ
  set χ : MvPolynomial (Fin N) E →ₐ[E] MvPolynomial ι E :=
    aeval fun j => ∑ k, C (R j k) * (X k - C (b k))
  have hχψ : χ.comp ψ = AlgHom.id E _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, ψ, χ, aeval_X, ℓ, map_add, map_sum, map_mul, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, AlgHom.id_apply, MvPolynomial.algebraMap_eq]
    have : ∑ j, C (M i j) * ∑ k, C (R j k) * (X k - C (b k))
        = ∑ k, C ((M * R) i k) * (X k - C (b k) : MvPolynomial ι E) := by
      simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [this, hMR]
    simp only [Matrix.one_apply, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hψinj : Function.Injective ψ := by
    intro p p' h
    have := congrArg χ h
    simpa [← AlgHom.comp_apply, hχψ] using this
  rw [algebraicIndependent_iff_injective_aeval] at hξ ⊢
  have hcomp : (aeval fun i => algebraMap E L (b i) + ∑ j, algebraMap E L (M i j) * ξ j)
      = (aeval ξ).comp ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ, ℓ, map_add, map_sum, map_mul, aeval_C, aeval_X]
  rw [hcomp]
  exact hξ.comp hψinj

/-- The affine relations: `λ M = 0` gives `Σ_i λ_i (u_i − b_i) = 0`. -/
theorem affine_relation {m N : ℕ} (ξ : Fin N → L) (M : Matrix (Fin m) (Fin N) E)
    (b : Fin m → E) (lam : Fin m → E) (hlam : Matrix.vecMul lam M = 0) :
    ∑ i, algebraMap E L (lam i) *
      ((algebraMap E L (b i) + ∑ j, algebraMap E L (M i j) * ξ j) - algebraMap E L (b i)) = 0 := by
  simp only [add_sub_cancel_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := congrFun hlam j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
  calc ∑ i, algebraMap E L (lam i) * (algebraMap E L (M i j) * ξ j)
      = algebraMap E L (∑ i, lam i * M i j) * ξ j := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    _ = 0 := by rw [hj, map_zero, zero_mul]

/-- **Lemma 4.4, any rank.** Some `rank M` of the coordinates `u = b + M ξ` are algebraically
independent over `E`, and every coordinate lies in the `E`-algebra they generate. Equivalently
(standard), they form a transcendence basis of `E[u]`, so `trdeg_E E(u) = rank M`. -/
theorem affine_trdeg_basis {m N : ℕ} (ξ : Fin N → L) (hξ : AlgebraicIndependent E ξ)
    (M : Matrix (Fin m) (Fin N) E) (b : Fin m → E) :
    let u : Fin m → L := fun i => algebraMap E L (b i) + ∑ j, algebraMap E L (M i j) * ξ j
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → Fin m), Function.Injective a ∧
      Fintype.card κ = M.rank ∧ AlgebraicIndependent E (u ∘ a) ∧
      ∀ i, u i ∈ Algebra.adjoin E (Set.range (u ∘ a)) := by
  classical
  intro u
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' E (fun i : Fin m => M i)
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← finrank_span_eq_card hli, hspan]
    rfl
  refine ⟨κ, inferInstance, a, ha, hcard, ?_, ?_⟩
  · have hrk : (M.submatrix a id).rank = Fintype.card κ := by
      rw [Matrix.rank_eq_finrank_span_row, ← finrank_span_eq_card hli]; rfl
    have := affine_algebraicIndependent ξ hξ (M.submatrix a id) (b ∘ a) hrk
    simpa [Function.comp_def] using this
  · intro i
    have hi : M i ∈ Submodule.span E (Set.range ((fun i : Fin m => M i) ∘ a)) := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hi
    rw [Finsupp.sum_fintype _ _ (by simp)] at hc
    have hMi : ∀ j, M i j = ∑ k, c k * M (a k) j := by
      intro j; rw [← hc]; simp [Finset.sum_apply]
    have hu : u i = algebraMap E L (b i) +
        ∑ k, algebraMap E L (c k) * (u (a k) - algebraMap E L (b (a k))) := by
      simp only [u, add_sub_cancel_left, hMi, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hu]
    have hmem : ∀ k, u (a k) ∈ Algebra.adjoin E (Set.range (u ∘ a)) :=
      fun k => Algebra.subset_adjoin ⟨k, rfl⟩
    refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sum_mem _ fun k _ => ?_)
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.sub_mem _ (hmem k) (Subalgebra.algebraMap_mem _ _))

end MahlerII.Spec
