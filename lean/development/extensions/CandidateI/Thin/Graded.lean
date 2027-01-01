import Mathlib

/-!
# Lemma `thincomp` (9.10)(i), (ii): the graded space and the commuting operators

Article I-R9, Lemma `thincomp` (`paper/thin.tex`).

Levels `V_l` (subspaces of a commutative `K`-algebra `S`, the printed series), an observation
`ob : S → V` (the printed `ob`, `V = K^𝔆`), `X_l = ob(V_l)`, series `F_o` (the printed `F_i^μ`) and
level-free maps `T̃_o` with `ob(F_o A) = T̃_o ob(A)` for `A ∈ V_l`, `l < k`, and `F_o V_l ⊂ V_{l+1}`
(printed: `ob_mul` in `CandidateI.Thin.Comp` and `F_i^μ A ∈ V_{l+1}`).

* `levels_maps`, `levels_comm`: `T̃_o X_l ⊂ X_{l+1}` for `l < k`, and `T̃_o T̃_{o'} = T̃_{o'} T̃_o`
  on `X_l` for `l + 2 ≤ k` (both equal `ob(F_o F_{o'} A)`).
* `Wsub X k = X_0 ⊕ ⋯ ⊕ X_k` inside `V^{k+1}`, `shiftOp T` sends level `l` to level `l+1` by `T`
  and is zero on `X_k` (the top level is dropped).
* `gradedOp`, `graded_commute`: the printed `T_{i,μ}` as pairwise commuting endomorphisms of `𝒲`
  (Lemma `thincomp`(i), the hypothesis `commB` of `rank_after_compression`).
* `dim_act_le`: Lemma `thincomp`(ii) from the inclusions `T_o X_0 ⊂ Ω_{i(o)} Y` (`i(o) < k`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {O : Type*}

section Levels

variable {S : Type*} [CommRing S] [Algebra K S]

theorem levels_maps (ob : S →ₗ[K] V) (Vl : ℕ → Submodule K S) (k : ℕ) (F : O → S)
    (Tt : O → V →ₗ[K] V) (hob : ∀ o, ∀ l < k, ∀ A ∈ Vl l, ob (F o * A) = Tt o (ob A))
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1)) :
    ∀ o, ∀ l < k, ∀ x ∈ (Vl l).map ob, Tt o x ∈ (Vl (l + 1)).map ob := by
  rintro o l hl _ ⟨A, hA, rfl⟩
  exact ⟨F o * A, hmul o l hl A hA, hob o l hl A hA⟩

theorem levels_comm (ob : S →ₗ[K] V) (Vl : ℕ → Submodule K S) (k : ℕ) (F : O → S)
    (Tt : O → V →ₗ[K] V) (hob : ∀ o, ∀ l < k, ∀ A ∈ Vl l, ob (F o * A) = Tt o (ob A))
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1)) :
    ∀ o o', ∀ l, l + 2 ≤ k → ∀ x ∈ (Vl l).map ob, Tt o (Tt o' x) = Tt o' (Tt o x) := by
  rintro o o' l hl _ ⟨A, hA, rfl⟩
  rw [← hob o' l (by omega) A hA, ← hob o (l + 1) (by omega) _ (hmul o' l (by omega) A hA),
    ← hob o l (by omega) A hA, ← hob o' (l + 1) (by omega) _ (hmul o l (by omega) A hA),
    ← mul_assoc, ← mul_assoc, mul_comm (F o)]

end Levels

section Graded

/-- The predecessor of a level (`0 ↦ 0`). -/
def prev {k : ℕ} (l : Fin (k + 1)) : Fin (k + 1) :=
  ⟨(l : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩

theorem prev_val {k : ℕ} (l : Fin (k + 1)) : ((prev l : Fin (k + 1)) : ℕ) = (l : ℕ) - 1 := rfl

/-- `X_0 ⊕ ⋯ ⊕ X_k` inside `V^{k+1}`. -/
def Wsub (X : ℕ → Submodule K V) (k : ℕ) : Submodule K (Fin (k + 1) → V) :=
  Submodule.pi Set.univ (fun l => X l)

/-- Level `l` is sent to level `l + 1` by `T`; level `0` receives `0`; level `k` is dropped. -/
noncomputable def shiftOp (k : ℕ) (T : V →ₗ[K] V) : (Fin (k + 1) → V) →ₗ[K] (Fin (k + 1) → V) :=
  LinearMap.pi fun l => if (l : ℕ) = 0 then 0 else T.comp (LinearMap.proj (prev l))

theorem shiftOp_apply (k : ℕ) (T : V →ₗ[K] V) (w : Fin (k + 1) → V) (l : Fin (k + 1)) :
    shiftOp k T w l = if (l : ℕ) = 0 then 0 else T (w (prev l)) := by
  unfold shiftOp
  rw [LinearMap.pi_apply]
  split_ifs <;> simp

theorem shiftOp_mem (X : ℕ → Submodule K V) (k : ℕ) (T : V →ₗ[K] V)
    (hmaps : ∀ l < k, ∀ x ∈ X l, T x ∈ X (l + 1)) :
    ∀ w ∈ Wsub X k, shiftOp k T w ∈ Wsub X k := by
  intro w hw
  simp only [Wsub, Submodule.mem_pi] at hw ⊢
  intro l _
  rw [shiftOp_apply]
  by_cases h : (l : ℕ) = 0
  · rw [ite_eq_left h]
    exact zero_mem _
  · rw [ite_eq_right h]
    have hl := l.isLt
    have h1 : ((prev l : Fin (k + 1)) : ℕ) + 1 = l := by rw [prev_val]; omega
    have := hmaps (prev l) (by rw [prev_val]; omega) (w (prev l)) (hw _ (Set.mem_univ _))
    rw [h1] at this
    exact this

theorem shiftOp_comm (X : ℕ → Submodule K V) (k : ℕ) (T T' : V →ₗ[K] V)
    (hcomm : ∀ l, l + 2 ≤ k → ∀ x ∈ X l, T (T' x) = T' (T x)) :
    ∀ w ∈ Wsub X k, shiftOp k T (shiftOp k T' w) = shiftOp k T' (shiftOp k T w) := by
  intro w hw
  simp only [Wsub, Submodule.mem_pi] at hw
  funext l
  have hl := l.isLt
  rw [shiftOp_apply, shiftOp_apply, shiftOp_apply, shiftOp_apply]
  by_cases h1 : (l : ℕ) = 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : ((prev l : Fin (k + 1)) : ℕ) = 0
  · rw [ite_eq_left h2, ite_eq_left h2, map_zero,
      map_zero]
  rw [ite_eq_right h2, ite_eq_right h2]
  rw [prev_val] at h2
  exact hcomm _ (by rw [prev_val, prev_val]; omega) _ (hw _ (Set.mem_univ _))

/-- The printed `T_{i,μ}` on `𝒲 = X_0 ⊕ ⋯ ⊕ X_k`. -/
noncomputable def gradedOp (X : ℕ → Submodule K V) (k : ℕ) (T : V →ₗ[K] V)
    (hmaps : ∀ l < k, ∀ x ∈ X l, T x ∈ X (l + 1)) : Module.End K (Wsub X k) :=
  (shiftOp k T).restrict (shiftOp_mem X k T hmaps)

/-- **Lemma `thincomp`(i)**: the `T_{i,μ}` are pairwise commuting endomorphisms of `𝒲`. -/
theorem graded_commute (X : ℕ → Submodule K V) (k : ℕ) (T T' : V →ₗ[K] V)
    (hmaps : ∀ l < k, ∀ x ∈ X l, T x ∈ X (l + 1))
    (hmaps' : ∀ l < k, ∀ x ∈ X l, T' x ∈ X (l + 1))
    (hcomm : ∀ l, l + 2 ≤ k → ∀ x ∈ X l, T (T' x) = T' (T x)) :
    Commute (gradedOp X k T hmaps) (gradedOp X k T' hmaps') := by
  show gradedOp X k T hmaps * gradedOp X k T' hmaps' = gradedOp X k T' hmaps' * gradedOp X k T hmaps
  refine LinearMap.ext fun w => Subtype.ext ?_
  simp only [Module.End.mul_apply, gradedOp, LinearMap.coe_restrict_apply]
  exact shiftOp_comm X k T T' hcomm w w.2

end Graded

section Dim

open Module

theorem finrank_biSup_le [FiniteDimensional K V] {ι' : Type*} (s : Finset ι')
    (Z : ι' → Submodule K V) (m : ℕ) (hZ : ∀ j, finrank K (Z j) ≤ m) :
    finrank K ↥(⨆ j ∈ s, Z j) ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha]
    calc finrank K ↥(Z a ⊔ ⨆ j ∈ s, Z j)
        ≤ finrank K (Z a) + finrank K ↥(⨆ j ∈ s, Z j) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ m + s.card * m := add_le_add (hZ a) ih
      _ = (s.card + 1) * m := by ring

/-- **Lemma `thincomp`(ii)**, linear-algebra step: if `T_o X_0 ⊂ Ω_{i(o)} Y` with `i(o) < k`, then
`dim 𝒪X_0 ≤ k dim Y` (printed: `Ω_i = diag(ζ_i^{ϱ(𝒞)})`, `Y = Y_d`, `dim Y_d = R_d`). -/
theorem dim_act_le [FiniteDimensional K V] {k : ℕ} (Ω : Fin k → V →ₗ[K] V)
    (Y X0 : Submodule K V) (T : O → V →ₗ[K] V) (i : O → Fin k)
    (h : ∀ o, X0.map (T o) ≤ Y.map (Ω (i o))) :
    finrank K ↥(⨆ o, X0.map (T o)) ≤ k * finrank K Y := by
  have h1 : (⨆ o, X0.map (T o)) ≤ ⨆ j ∈ (Finset.univ : Finset (Fin k)), Y.map (Ω j) :=
    iSup_le fun o => (h o).trans (le_biSup (fun j => Y.map (Ω j)) (Finset.mem_univ (i o)))
  calc finrank K ↥(⨆ o, X0.map (T o))
      ≤ finrank K ↥(⨆ j ∈ (Finset.univ : Finset (Fin k)), Y.map (Ω j)) :=
        Submodule.finrank_mono h1
    _ ≤ (Finset.univ : Finset (Fin k)).card * finrank K Y :=
        finrank_biSup_le _ _ _ fun j => Submodule.finrank_map_le _ _
    _ = k * finrank K Y := by rw [Finset.card_univ, Fintype.card_fin]

end Dim

end CandidateI.Thin.Comp
