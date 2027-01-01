import CandidateI.Thin.CompIii
import CandidateI.Thin.CompDim

/-!
# Proposition `thinrank` from the inputs of Lemma `thincomp`

Article I-R9, Lemma `thincomp` and Proposition `thinrank` (`paper/thin.tex`). `thinrank_abstract`
feeds `rank_chain` with: `commB` from `graded_commute`, `hdim` from `finrank_X0copy` and `dim_X0`,
`hii` from `act_X0copy_le` and `thincomp_ii`, `hiii` from `thincomp_iii_abstract`. The hypotheses
are the series-level data of the printed proof in abstract form:

* levels `V_l`, operators `F_o`, with `ob(F_o A) = T_o ob(A)` and `F_o V_l ⊂ V_{l+1}` for `l < k`
  (`thincomp_i_packets` gives them from the packets);
* `V_0` spanned by the columns-without-`f` `z^{j_a} Y_a` (printed `z^j (y°)^ν`), `|Γ| = E·C(t−r+d,d)`;
* `F_o = f_o(ζ_{i(o)} z)` with `Y_a(ζ z) = Y_a(z)`, the observations of `z^{j_a} Y_a f_o` in `Y`
  (printed `Y_d`, `R_d = dim Y_d`), and `ζ^{n−j} = ω(𝒞)` on the supports (`rho_spec`);
* series `D_λ` (`|Λ| = C((k−1)r+d,d)`) in the span of products of `k` operators
  (`diff_prod_mem`, `spanM_le_words`);
* the order bounds for `z^{j_a} Y_a` and for `z^{j_a} Y_a D_λ`, and the clean support (Lemma
  `thinpack`(iii)) as in `ob_indep_order`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module CandidateI.Petridis PowerSeries

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {O : Type*} [Fintype O]

theorem thinrank_abstract (C : ι → Finset ℕ) {α : K} (hα : α ≠ 0) (Vl : ℕ → Submodule K K⟦X⟧)
    {k : ℕ} (hk : 0 < k) (F : O → K⟦X⟧) (T : O → (ι → K) →ₗ[K] (ι → K))
    (hob : ∀ o, ∀ l < k, ∀ A ∈ Vl l, ob C α (F o * A) = T o (ob C α A))
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1))
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (j : Γ → ℕ) (Y0 : Γ → K⟦X⟧)
    (hV0 : Vl 0 = Submodule.span K (Set.range fun a => X ^ j a * Y0 a))
    (f : O → K⟦X⟧) (i : O → Fin k) (ζ : Fin k → K) (hF : ∀ o, F o = rescale (ζ (i o)) (f o))
    (ω : Fin k → ι → K) (Ycol : Submodule K (ι → K))
    (hinv : ∀ i' a, rescale (ζ i') (Y0 a) = Y0 a)
    (hcol : ∀ o a, ob C α (X ^ j a * (Y0 a * f o)) ∈ Ycol)
    (hrep : ∀ o a c, ∀ n ∈ C c, PowerSeries.coeff n (X ^ j a * (Y0 a * f o)) ≠ 0 →
      ζ (i o) ^ (n - j a) = ω (i o) c)
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (D : Λ → K⟦X⟧)
    (hD : ∀ lm, D lm ∈ Submodule.span K {y | ∃ w : List O, w.length = k ∧ y = (w.map F).prod})
    (Pf : Set ℕ) {J0 : ℝ} {R : ℕ} (hJR : J0 < R) (hCR : ∀ c, ∀ n ∈ C c, n < R)
    (hcover : ∀ n ∈ Pf, (n : ℝ) ≤ J0 → ∃ c, n ∈ C c)
    (hord0 : ∀ c : Γ → K, c ≠ 0 →
      ∃ w : ℕ, (w : ℝ) ≤ J0 ∧ PowerSeries.coeff w (∑ a, c a • (X ^ j a * Y0 a)) ≠ 0)
    (hord : ∀ c : Γ × Λ → K, c ≠ 0 → ∃ w : ℕ, (w : ℝ) ≤ J0 ∧
      PowerSeries.coeff w (∑ m, c m • ((X ^ j m.1 * Y0 m.1) * D m.2)) ≠ 0)
    (Qcl : Set ℕ) (hcl0 : ∀ a, SuppOn R Qcl (X ^ j a * Y0 a))
    (hcl : ∀ m : Γ × Λ, SuppOn R Qcl ((X ^ j m.1 * Y0 m.1) * D m.2))
    (hQ : ∀ n ∈ Qcl, n < R → n ∈ Pf)
    (hdist : ∀ c, ∀ a ∈ C c, ∀ b ∈ C c, a ∈ Qcl → b ∈ Qcl → a = b)
    {t r d E : ℕ} (hrt : r ≤ t) (hd : 0 < d) (hE0 : 0 < E)
    (hΓ : Fintype.card Γ = E * (t - r + d).choose d)
    (hΛ : Fintype.card Λ = ((k - 1) * r + d).choose d)
    {c₀ H G : ℝ} (hc₀ : 0 ≤ c₀) (hH : 0 ≤ H) (hG : 0 < G) (hE : c₀ * H / G ≤ E) :
    c₀ / (k * (t - r).factorial * (((k - 1) * r).factorial : ℝ) ^ (1 / (k : ℝ))) * (H / G) *
        (d : ℝ) ^ ((t : ℝ) - r / k) ≤ finrank K Ycol := by
  have hmaps := levels_maps (ob C α) Vl k F T hob hmul
  have hcomm := levels_comm (ob C α) Vl k F T hob hmul
  have hX0 : (Vl 0).map (ob C α) =
      (Submodule.span K (Set.range fun a => X ^ j a * Y0 a)).map (ob C α) := by rw [hV0]
  have hdimX0 : finrank K ((Vl 0).map (ob C α)) = E * (t - r + d).choose d := by
    rw [hX0, dim_X0 C hα Pf hJR hCR hcover (fun a => X ^ j a * Y0 a) hord0 Qcl hcl0 hQ hdist, hΓ]
  have hT : ∀ o a, ob C α (rescale (ζ (i o)) (f o) * (X ^ j a * Y0 a)) =
      T o (ob C α (X ^ j a * Y0 a)) := by
    intro o a
    rw [← hF o]
    refine hob o 0 hk _ ?_
    rw [hV0]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hii0 := thincomp_ii C α j Y0 f i ζ ω T Ycol hinv hT hcol hrep
  rw [← hX0] at hii0
  refine rank_chain (fun o => gradedOp (fun l => (Vl l).map (ob C α)) k (T o) (hmaps o))
    (fun o o' => graded_commute _ k _ _ (hmaps o) (hmaps o') (hcomm o o'))
    (X0copy (fun l => (Vl l).map (ob C α)) k) hk hrt hd hE0 ?_ ?_ ?_ hc₀ hH hG hE
  · rw [finrank_X0copy]
    exact hdimX0
  · exact (act_X0copy_le _ k hk T hmaps).trans hii0
  · intro Xs hXs
    rw [← hΛ]
    exact thincomp_iii_abstract C hα Vl k F T hob hmul hmaps (fun a => X ^ j a * Y0 a) hV0 D hD
      Pf hJR hCR hcover hord Qcl hcl hQ hdist Xs hXs

end CandidateI.Thin.Comp
