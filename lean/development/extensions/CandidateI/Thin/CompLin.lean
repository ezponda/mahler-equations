import Mathlib

/-!
# Two linear-algebra steps of Lemma `thincomp`(iii), in abstract form

* `li_of_basis_inj`: the images of a basis of `X` under a map injective on `X` are independent.
* `card_le_finrank_of_li`: vectors of a subspace `U` whose images under a linear map are
  independent number at most `dim U`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]

theorem li_of_basis_inj (Xs : Submodule K W) {n : ℕ} (bX : Basis (Fin n) K Xs) (f : W →ₗ[K] V)
    (hinj : Function.Injective (f.comp Xs.subtype)) (y : Fin n → V)
    (hy : ∀ γ, y γ = f (bX γ)) : LinearIndependent K y := by
  have h : y = (f.comp Xs.subtype) ∘ bX := by
    funext γ
    exact hy γ
  rw [h]
  exact bX.linearIndependent.map' _ (LinearMap.ker_eq_bot_of_injective hinj)

theorem card_le_finrank_of_li (U : Submodule K W) [FiniteDimensional K U] {P : Type*} [Fintype P]
    (u : P → W) (hu : ∀ p, u p ∈ U) (f : W →ₗ[K] V)
    (hli : LinearIndependent K (fun p => f (u p))) : Fintype.card P ≤ finrank K U := by
  have hv : LinearIndependent K (fun p => (⟨u p, hu p⟩ : U)) :=
    LinearIndependent.of_comp (f.comp U.subtype) hli
  exact hv.fintype_card_le_finrank

end CandidateI.Thin.Comp
