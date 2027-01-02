import CandidateI.Thin.CompIndep
import CandidateI.Thin.Rank

/-!
# Lemma `thincomp`: levels of `𝒲` and the input `hii` of `rank_chain`

Article I, Lemma `thincomp` and Proposition `thinrank` (`papers/I/thin.tex`). In
`𝒲 = X_0 ⊕ ⋯ ⊕ X_k` (`Wsub`), `emb l` puts `X_l` at level `l`, `ev l` reads level `l`, and
`Lev l` is the subspace of elements concentrated at level `l`.

* `finrank_le_of_level`: a subspace concentrated at level `l` whose level-`l` components lie in
  `Z` has dimension `≤ dim Z`.
* `finrank_X0copy`: the level-`0` copy `X₀' = emb 0 (X_0)` has `dim X₀' = dim X_0`.
* `gradedOp_emb`: `B_o (emb l x) = emb (l+1) (T_o x)` for `l < k`.
* `act_X0copy_le`: `dim 𝒪X₀' ≤ dim (Σ_o T_o X_0)`; with `thincomp_ii` this is the input `hii`
  of `rank_chain`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module CandidateI.Petridis

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {O : Type*}

/-- The level-`l` component. -/
def ev (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1)) : Wsub X k →ₗ[K] V :=
  (LinearMap.proj l).comp (Wsub X k).subtype

theorem ev_apply (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1)) (w : Wsub X k) :
    ev X k l w = (w : Fin (k + 1) → V) l := rfl

/-- The elements of `𝒲` concentrated at level `l`. -/
def Lev (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1)) : Submodule K (Wsub X k) where
  carrier := {w | ∀ l' ≠ l, (w : Fin (k + 1) → V) l' = 0}
  add_mem' := by
    intro a b ha hb l' hl'
    simp [ha l' hl', hb l' hl']
  zero_mem' := by
    intro l' _
    rfl
  smul_mem' := by
    intro c a ha l' hl'
    simp [ha l' hl']

theorem mem_Lev {X : ℕ → Submodule K V} {k : ℕ} {l : Fin (k + 1)} {w : Wsub X k} :
    w ∈ Lev X k l ↔ ∀ l' ≠ l, (w : Fin (k + 1) → V) l' = 0 := Iff.rfl

theorem single_mem (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1)) (x : X l) :
    Pi.single (M := fun _ => V) l (x : V) ∈ Wsub X k := by
  refine Submodule.mem_pi.mpr fun l' _ => ?_
  by_cases h : l' = l
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

/-- `X_l` placed at level `l`. -/
noncomputable def emb (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1)) : X l →ₗ[K] Wsub X k :=
  LinearMap.codRestrict (Wsub X k) ((LinearMap.single K (fun _ => V) l).comp (X l).subtype)
    (single_mem X k l)

theorem emb_apply (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1)) (x : X l) :
    ((emb X k l x : Wsub X k) : Fin (k + 1) → V) = Pi.single l (x : V) := rfl

theorem emb_injective (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1)) :
    Function.Injective (emb X k l) := by
  intro a b hab
  have h := congrArg (fun w : Wsub X k => (w : Fin (k + 1) → V) l) hab
  simp only [emb_apply, Pi.single_eq_same] at h
  exact Subtype.ext h

theorem finrank_le_of_level (X : ℕ → Submodule K V) (k : ℕ) (l : Fin (k + 1))
    (U : Submodule K (Wsub X k)) (Z : Submodule K V) [FiniteDimensional K U]
    [FiniteDimensional K Z] (hU : U ≤ Lev X k l) (hZ : ∀ w ∈ U, ev X k l w ∈ Z) :
    finrank K U ≤ finrank K Z := by
  let f : U →ₗ[K] V := (ev X k l).comp U.subtype
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext l'
    by_cases h : l' = l
    · subst h
      exact hab
    · rw [mem_Lev.mp (hU a.2) l' h, mem_Lev.mp (hU b.2) l' h]
  have h1 : finrank K (LinearMap.range f) = finrank K U := LinearMap.finrank_range_of_inj hinj
  have h2 : LinearMap.range f ≤ Z := by
    rintro _ ⟨a, rfl⟩
    exact hZ a a.2
  rw [← h1]
  exact Submodule.finrank_mono h2

/-- The level-`0` copy of `X_0` in `𝒲`. -/
noncomputable def X0copy (X : ℕ → Submodule K V) (k : ℕ) : Submodule K (Wsub X k) :=
  LinearMap.range (emb X k 0)

theorem finrank_X0copy (X : ℕ → Submodule K V) (k : ℕ) [FiniteDimensional K (X 0)] :
    finrank K (X0copy X k) = finrank K (X 0) :=
  LinearMap.finrank_range_of_inj (emb_injective X k 0)

theorem gradedOp_emb (X : ℕ → Submodule K V) (k : ℕ) (T : V →ₗ[K] V)
    (hmaps : ∀ l < k, ∀ x ∈ X l, T x ∈ X (l + 1)) (l : Fin (k + 1)) (hl : (l : ℕ) < k)
    (x : X l) :
    ((gradedOp X k T hmaps (emb X k l x) : Wsub X k) : Fin (k + 1) → V) =
      Pi.single (⟨(l : ℕ) + 1, by omega⟩ : Fin (k + 1)) (T x) := by
  funext l'
  simp only [gradedOp, LinearMap.coe_restrict_apply]
  rw [shiftOp_apply, emb_apply]
  by_cases h0 : (l' : ℕ) = 0
  · rw [ite_eq_left h0]
    have : l' ≠ ⟨(l : ℕ) + 1, by omega⟩ := by
      intro h
      rw [h] at h0
      simp at h0
    rw [Pi.single_eq_of_ne this]
  · rw [ite_eq_right h0]
    by_cases h1 : (l' : ℕ) = (l : ℕ) + 1
    · have e1 : l' = ⟨(l : ℕ) + 1, by omega⟩ := Fin.ext h1
      have e2 : prev l' = l := Fin.ext (by rw [prev_val]; omega)
      rw [e2, Pi.single_eq_same, e1, Pi.single_eq_same]
    · have e1 : l' ≠ ⟨(l : ℕ) + 1, by omega⟩ := fun h => h1 (by rw [h])
      have e2 : prev l' ≠ l := fun h => h1 (by rw [← h, prev_val]; omega)
      rw [Pi.single_eq_of_ne e2, map_zero, Pi.single_eq_of_ne e1]

/-- **Input `hii`**: `dim 𝒪X₀' ≤ dim Σ_o T_o X_0` in `𝒲`, for `k ≥ 1`. -/
theorem act_X0copy_le [FiniteDimensional K V] (X : ℕ → Submodule K V) (k : ℕ) (hk : 0 < k)
    (T : O → V →ₗ[K] V) (hmaps : ∀ o, ∀ l < k, ∀ x ∈ X l, T o x ∈ X (l + 1)) :
    finrank K (act (fun o => gradedOp X k (T o) (hmaps o)) (X0copy X k)) ≤
      finrank K ↥(⨆ o, (X 0).map (T o)) := by
  let l1 : Fin (k + 1) := ⟨1, by omega⟩
  let Z : Submodule K V := ⨆ o, (X 0).map (T o)
  let S : Submodule K (Wsub X k) := Lev X k l1 ⊓ Z.comap (ev X k l1)
  have hS : act (fun o => gradedOp X k (T o) (hmaps o)) (X0copy X k) ≤ S := by
    refine iSup_le fun o => ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have h := gradedOp_emb X k (T o) (hmaps o) 0 hk x
    refine ⟨mem_Lev.mpr fun l' hl' => ?_, ?_⟩
    · rw [h]
      exact Pi.single_eq_of_ne hl' _
    · show ev X k l1 _ ∈ Z
      rw [ev_apply, h]
      have e : (⟨((0 : Fin (k + 1)) : ℕ) + 1, by rw [Fin.val_zero]; omega⟩ : Fin (k + 1)) = l1 :=
        Fin.ext (by simp [l1])
      rw [e, Pi.single_eq_same]
      exact Submodule.mem_iSup_of_mem o ⟨x, x.2, rfl⟩
  calc finrank K (act (fun o => gradedOp X k (T o) (hmaps o)) (X0copy X k))
      ≤ finrank K S := Submodule.finrank_mono hS
    _ ≤ finrank K Z := finrank_le_of_level X k l1 S Z inf_le_left fun w hw => hw.2

end CandidateI.Thin.Comp
