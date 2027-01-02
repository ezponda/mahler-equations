import CandidateI.Thin.CompIndep

/-!
# Lemma `thincomp`(iii), first assertion: `dim X_0`

Article I, proof of Lemma `thincomp`(iii) (`papers/I/thin.tex`): "Taking only `λ = 0` and the
series `z^j (y°)^ν` themselves, the same argument shows that their observations are independent,
which gives `dim X_0`." With `V_0` spanned by a finite family `g` (printed: `z^j (y°)^ν`,
`j ∈ 𝓔`, `|ν| ≤ d`), the order bound for `g` and the clean-support hypotheses of
`ob_indep_order`, `dim X_0 = dim ob(V_0)` is the number of members of `g`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries

variable {K : Type*} [Field K] {ι : Type*}

theorem dim_X0 (C : ι → Finset ℕ) {α : K} (hα : α ≠ 0) (Pf : Set ℕ) {J0 : ℝ} {R : ℕ}
    (hJR : J0 < R) (hCR : ∀ c, ∀ n ∈ C c, n < R)
    (hcover : ∀ n ∈ Pf, (n : ℝ) ≤ J0 → ∃ c, n ∈ C c)
    {Mon0 : Type*} [Fintype Mon0] [DecidableEq Mon0] (g : Mon0 → K⟦X⟧)
    (hord : ∀ c : Mon0 → K, c ≠ 0 →
      ∃ w : ℕ, (w : ℝ) ≤ J0 ∧ PowerSeries.coeff w (∑ m, c m • g m) ≠ 0)
    (Qcl : Set ℕ) (hcl : ∀ m, SuppOn R Qcl (g m)) (hQ : ∀ n ∈ Qcl, n < R → n ∈ Pf)
    (hdist : ∀ c, ∀ a ∈ C c, ∀ b ∈ C c, a ∈ Qcl → b ∈ Qcl → a = b) :
    finrank K ((Submodule.span K (Set.range g)).map (ob C α)) = Fintype.card Mon0 := by
  have hind := ob_indep_order C hα Pf hJR hCR hcover g hord Qcl hcl hQ hdist
    (fun β => Pi.single β (1 : K))
    (by convert (Pi.basisFun K Mon0).linearIndependent using 1; funext β; simp)
  have hind' : LinearIndependent K ((ob C α) ∘ g) := by
    convert hind using 1
    funext β
    simp [Pi.single_apply]
  rw [Submodule.map_span, ← Set.range_comp]
  exact finrank_span_eq_card hind'

end CandidateI.Thin.Comp
