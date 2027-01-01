import Common.Degree
import MixedIdeal

/-!
# Joint rank and affine relations (Theorem `mixed:weights`, (i), last paragraph)

Two affine lists `u = b + M ξ` and `u' = b' + M' ξ'` over `K`, with `ξ, ξ'`
jointly algebraically independent. The rank of `diag(M, M')` is the sum of
the ranks (`rank_fromBlocks_zero`), and Lemma `main:affine` applied to the
combined matrix and to each block gives both formulas of (i)
(`joint_formulas`): the ideal of `(u, u')` is the sum of the extended ideals
(beta lemma `BetaII.MixedIdeal.ideal_sum`) and the transcendence degrees add.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open MvPolynomial

section Rank
variable {K : Type*} [Field K]

theorem rank_fromBlocks_zero {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] (A : Matrix m n K) (D : Matrix m' n' K) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let eN := LinearEquiv.sumArrowLequivProdArrow n n' K K
  let eM := LinearEquiv.sumArrowLequivProdArrow m m' K K
  have h : (Matrix.fromBlocks A 0 0 D).mulVecLin =
      eM.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap D.mulVecLin) ∘ₗ eN.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i
    rcases i with i | i
    · simp [eM, eN, Matrix.fromBlocks_mulVec]
      rfl
    · simp [eM, eN, Matrix.fromBlocks_mulVec]
      rfl
  unfold Matrix.rank
  rw [h, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ eN.range,
    LinearEquiv.finrank_map_eq]
  exact BetaII.MixedIdeal.rank_add _ _

end Rank

section Joint
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem joint_formulas {m m' d d' : ℕ} (u : Fin m → L) (u' : Fin m' → L)
    (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K) (ξ : Fin d → L)
    (b' : Fin m' → K) (M' : Matrix (Fin m') (Fin d') K) (ξ' : Fin d' → L)
    (hu : ∀ i, u i = algebraMap K L (b i) + ∑ j, algebraMap K L (M i j) * ξ j)
    (hu' : ∀ i, u' i = algebraMap K L (b' i) + ∑ j, algebraMap K L (M' i j) * ξ' j)
    (hξ : AlgebraicIndependent K (Sum.elim ξ ξ')) :
    RingHom.ker (aeval (R := K) (Sum.elim u u')) =
        Ideal.map (rename (R := K) Sum.inl) (RingHom.ker (aeval (R := K) u)) ⊔
        Ideal.map (rename (R := K) Sum.inr) (RingHom.ker (aeval (R := K) u')) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim u u'))) =
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) +
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range u')) := by
  have hb : u = BetaII.MixedIdeal.block b M ξ := funext fun i => by
    show u i = algebraMap K L (b i) + ∑ j, M i j • ξ j
    rw [hu i]
    simp only [Algebra.smul_def]
  have hb' : u' = BetaII.MixedIdeal.block b' M' ξ' := funext fun i => by
    show u' i = algebraMap K L (b' i) + ∑ j, M' i j • ξ' j
    rw [hu' i]
    simp only [Algebra.smul_def]
  constructor
  · have h := BetaII.MixedIdeal.ideal_sum b M ξ b' M' ξ' hξ
    rw [← hb, ← hb'] at h
    exact h
  · have h1 := (AffineElimination.affine_elimination (E := K) (ξ := ξ) M b u
      (hξ.comp Sum.inl Sum.inl_injective) hu).1
    have h2 := (AffineElimination.affine_elimination (E := K) (ξ := ξ') M' b' u'
      (hξ.comp Sum.inr Sum.inr_injective) hu').1
    have h3 := (AffineElimination.affine_elimination (E := K) (ξ := Sum.elim ξ ξ')
      (Matrix.fromBlocks M 0 0 M') (Sum.elim b b') (Sum.elim u u') hξ (by
        rintro (i | i)
        · simp [hu i, Fintype.sum_sum_type]
        · simp [hu' i, Fintype.sum_sum_type])).1
    rw [h1, h2, h3, rank_fromBlocks_zero, Nat.cast_add]

end Joint

end CandidateII.Mixed
