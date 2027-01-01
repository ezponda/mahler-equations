import CandidateI.Thin.Observe
import CandidateI.Thin.Graded

/-!
# Lemma `thincomp` (9.10)(i), assembled

Article I-R9, Lemma `thincomp`(i) (`paper/thin.tex`). For levels `V_l ⊂ K⟦z⟧` (`l ≤ k`), series
`F_o` (the printed `F_i^μ`, `|μ| ≤ d`) with `F_o V_l ⊂ V_{l+1}`, and the printed claim on supports
and packets (hypotheses `hτ`, `hτR`, see `CandidateI.Thin.Comp.ob_mul`), the observation
`ob(F_o A)` depends only on `ob(A)` through the level-free map `T̃_o = Tmap α F_o R τ_o`, and the
induced maps `T_o : X_l → X_{l+1}`, zero on `X_k`, are pairwise commuting endomorphisms of
`𝒲 = X_0 ⊕ ⋯ ⊕ X_k`, `X_l = ob(V_l)`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries

variable {K : Type*} [Field K] {ι : Type*} {O : Type*}

/-- **Lemma `thincomp`(i)**. -/
theorem thincomp_i (C : ι → Finset ℕ) (α : K) {R k : ℕ} (hC : ∀ c, ∀ n ∈ C c, n < R)
    (Vl : ℕ → Submodule K K⟦X⟧) (P : ℕ → Set ℕ) (F : O → K⟦X⟧) (EF : O → Set ℕ)
    (τ : O → ℕ → ι → Option ι)
    (hF : ∀ o, ∀ e < R, PowerSeries.coeff e (F o) ≠ 0 → e ∈ EF o)
    (hA : ∀ l < k, ∀ A ∈ Vl l, ∀ n < R, PowerSeries.coeff n A ≠ 0 → n ∈ P l)
    (hτ : ∀ o, ∀ l < k, ∀ e ∈ EF o, ∀ c', ∀ n ∈ P l, e + n < R →
      (e + n ∈ C c' ↔ ∃ c, τ o e c' = some c ∧ n ∈ C c))
    (hτR : ∀ o, ∀ l < k, ∀ e ∈ EF o, ∀ c' c, τ o e c' = some c → ∀ n ∈ C c, n ∈ P l →
      e + n < R)
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1)) :
    (∀ o, ∀ l < k, ∀ A ∈ Vl l, ob C α (F o * A) = Tmap α (F o) R (τ o) (ob C α A)) ∧
    ∃ B : O → Module.End K (Wsub (fun l => (Vl l).map (ob C α)) k),
      (∀ o o', Commute (B o) (B o')) ∧
      ∀ o (w : Wsub (fun l => (Vl l).map (ob C α)) k) (l : Fin (k + 1)),
        (B o w : Fin (k + 1) → ι → K) l =
          if (l : ℕ) = 0 then 0 else Tmap α (F o) R (τ o) ((w : Fin (k + 1) → ι → K) (prev l)) := by
  have hob : ∀ o, ∀ l < k, ∀ A ∈ Vl l,
      ob C α (F o * A) = Tmap α (F o) R (τ o) (ob C α A) := fun o l hl A hAV =>
    ob_mul C α hC (F o) A (EF o) (P l) (hF o) (hA l hl A hAV) (τ o) (hτ o l hl) (hτR o l hl)
  have hmaps := levels_maps (ob C α) Vl k F (fun o => Tmap α (F o) R (τ o)) hob hmul
  have hcomm := levels_comm (ob C α) Vl k F (fun o => Tmap α (F o) R (τ o)) hob hmul
  refine ⟨hob, fun o => gradedOp _ k _ (hmaps o), fun o o' =>
    graded_commute _ k _ _ (hmaps o) (hmaps o') (hcomm o o'), fun o w l => ?_⟩
  simp only [gradedOp, LinearMap.coe_restrict_apply]
  exact shiftOp_apply k _ _ l

/-- **Lemma `thincomp`(iii), independence step**: if every nontrivial combination `Φ` of the series
`Φ_j` has an index `w` that is the only index of its packet `𝒞 ∈ 𝔆` with a nonzero coefficient
(printed: `w = ord₀ Φ < JH` by Theorem `fixedorder`, and Lemma `thinpack`(iii) on the clean
support), then the observations `ob(Φ_j)` are linearly independent. -/
theorem ob_linearIndependent (C : ι → Finset ℕ) {α : K} (hα : α ≠ 0) {h : ℕ}
    (Φ : Fin h → K⟦X⟧)
    (hiso : ∀ g : Fin h → K, g ≠ 0 → ∃ c w, w ∈ C c ∧
      PowerSeries.coeff w (∑ j, g j • Φ j) ≠ 0 ∧
      ∀ n ∈ C c, n ≠ w → PowerSeries.coeff n (∑ j, g j • Φ j) = 0) :
    LinearIndependent K (fun j => ob C α (Φ j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hg0 : g ≠ 0 := by
    intro h0
    apply hne
    intro i
    rw [h0]
    rfl
  obtain ⟨c, w, hw, hΦw, hiso'⟩ := hiso g hg0
  apply ob_ne_zero C hα _ hw hΦw hiso'
  simp only [map_sum, map_smul]
  exact hg

end CandidateI.Thin.Comp
