import CandidateI.Thin.CompWords
import CandidateI.Thin.CompRows
import CandidateI.Thin.CompLin

/-!
# Lemma `thincomp`(iii), second inequality, abstract form

Article I-R9, proof of Lemma `thincomp`(iii) (`paper/thin.tex`). For `X ⊂ X₀'` (the level-`0`
copy of `X_0` in `𝒲`), `dim 𝒪^k X ≥ dim X · |Λ|`, where `Λ` indexes series `D_λ` that are
combinations of products of `k` series `F_o` (printed: `D_λ = ∏_{i ≥ 2}(F_i − F_1)^{λ_i}`,
`Σ|λ_i| ≤ d`, expanded by `diff_prod_mem`), under the order bound for the monomials
`g_m D_λ` (`g_m` spanning `V_0`; printed: `z^j (y°)^ν`) and the clean-support hypotheses of
`ob_indep_order`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module CandidateI.Petridis PowerSeries

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {O : Type*}

theorem thincomp_iii_abstract (C : ι → Finset ℕ) {α : K} (hα : α ≠ 0) (Vl : ℕ → Submodule K K⟦X⟧)
    (k : ℕ) (F : O → K⟦X⟧) (T : O → (ι → K) →ₗ[K] (ι → K))
    (hob : ∀ o, ∀ l < k, ∀ A ∈ Vl l, ob C α (F o * A) = T o (ob C α A))
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1))
    (hmaps : ∀ o, ∀ l < k, ∀ x ∈ (Vl l).map (ob C α), T o x ∈ (Vl (l + 1)).map (ob C α))
    {Mon0 Λ : Type*} [Fintype Mon0] [Fintype Λ] [DecidableEq Λ] (g : Mon0 → K⟦X⟧)
    (hV0 : Vl 0 = Submodule.span K (Set.range g)) (D : Λ → K⟦X⟧)
    (hD : ∀ lm, D lm ∈ Submodule.span K {y | ∃ w : List O, w.length = k ∧ y = (w.map F).prod})
    (Pf : Set ℕ) {J0 : ℝ} {R : ℕ} (hJR : J0 < R) (hCR : ∀ c, ∀ n ∈ C c, n < R)
    (hcover : ∀ n ∈ Pf, (n : ℝ) ≤ J0 → ∃ c, n ∈ C c)
    (hord : ∀ c : Mon0 × Λ → K, c ≠ 0 →
      ∃ w : ℕ, (w : ℝ) ≤ J0 ∧ PowerSeries.coeff w (∑ m, c m • (g m.1 * D m.2)) ≠ 0)
    (Qcl : Set ℕ) (hcl : ∀ m : Mon0 × Λ, SuppOn R Qcl (g m.1 * D m.2))
    (hQ : ∀ n ∈ Qcl, n < R → n ∈ Pf)
    (hdist : ∀ c, ∀ a ∈ C c, ∀ b ∈ C c, a ∈ Qcl → b ∈ Qcl → a = b)
    (Xs : Submodule K (Wsub (fun l => (Vl l).map (ob C α)) k))
    (hXs : Xs ≤ X0copy (fun l => (Vl l).map (ob C α)) k) :
    finrank K Xs * Fintype.card Λ ≤
      finrank K ((act fun o => gradedOp (fun l => (Vl l).map (ob C α)) k (T o) (hmaps o))^[k]
        Xs) := by
  classical
  have : Module.Free K Xs := Module.Free.of_divisionRing K Xs
  obtain ⟨n, hn, ⟨bX⟩⟩ : ∃ n, finrank K Xs = n ∧ Nonempty (Basis (Fin n) K Xs) :=
    ⟨_, rfl, ⟨Module.finBasis K Xs⟩⟩
  have hrep : ∀ γ : Fin n, ∃ a : Mon0 → K,
      ((bX γ : Wsub (fun l => (Vl l).map (ob C α)) k) : Fin (k + 1) → ι → K) = Pi.single 0 (ob C α (∑ m, a m • g m)) := by
    intro γ
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hXs (bX γ).2)
    obtain ⟨A, hA, hAx⟩ := Submodule.mem_map.mp x.2
    have hA' : A ∈ Vl 0 := by simpa using hA
    rw [hV0] at hA'
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hA'
    refine ⟨a, ?_⟩
    rw [← hx, emb_apply, hAx]
  choose a ha using hrep
  obtain ⟨A, hAdef⟩ : ∃ A : Fin n → K⟦X⟧, A = fun γ => ∑ m, a γ m • g m :=
    ⟨_, rfl⟩
  have hA : ∀ γ, A γ = ∑ m, a γ m • g m := fun γ => by rw [hAdef]
  have h0 : (0 : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
  have ha' : ∀ γ, ((bX γ : Wsub (fun l => (Vl l).map (ob C α)) k) : Fin (k + 1) → ι → K) =
      Pi.single (⟨0, by omega⟩ : Fin (k + 1)) (ob C α (A γ)) := fun γ => by
    rw [ha γ, hA γ, h0]
  have hA0 : ∀ γ, A γ ∈ Vl 0 := fun γ => by
    rw [hA γ, hV0]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  -- the vectors `ob(D_λ A_γ)` at level `k` lie in `𝒪^k X`
  have hvec : ∀ γ lm, ∃ u ∈ (act (fun o => gradedOp (fun l => (Vl l).map (ob C α)) k (T o) (hmaps o)))^[k] Xs,
      ((u : Wsub (fun l => (Vl l).map (ob C α)) k) : Fin (k + 1) → ι → K) = Pi.single (Fin.last k) (ob C α (D lm * A γ)) := by
    intro γ lm
    suffices H : ∀ y ∈ Submodule.span K {y | ∃ w : List O, w.length = k ∧ y = (w.map F).prod},
        ∃ u ∈ (act (fun o => gradedOp (fun l => (Vl l).map (ob C α)) k (T o) (hmaps o)))^[k] Xs,
          ((u : Wsub (fun l => (Vl l).map (ob C α)) k) : Fin (k + 1) → ι → K) = Pi.single (Fin.last k) (ob C α (y * A γ)) from
      H _ (hD lm)
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      have hwv := (word_value (ob C α) Vl k F T hob hmul hmaps 0 (A γ) (hA0 γ) w (by omega)
        (bX γ : Wsub (fun l => (Vl l).map (ob C α)) k) (ha' γ)).2
      refine ⟨_, ?_, hwv.trans ?_⟩
      · have := word_mem_iter (fun o => gradedOp (fun l => (Vl l).map (ob C α)) k (T o) (hmaps o)) Xs w (bX γ) (bX γ).2
        rwa [hw] at this
      · congr 1
        exact Fin.ext (by simp [hw])
    | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [zero_mul, map_zero]
      simp
    | add y z _ _ hy hz =>
      obtain ⟨u, hu, hu'⟩ := hy
      obtain ⟨v, hv, hv'⟩ := hz
      refine ⟨u + v, Submodule.add_mem _ hu hv, ?_⟩
      rw [add_mul, map_add, Pi.single_add, Submodule.coe_add, hu', hv']
    | smul c y _ hy =>
      obtain ⟨u, hu, hu'⟩ := hy
      refine ⟨c • u, Submodule.smul_mem _ c hu, ?_⟩
      rw [smul_mul_assoc, map_smul, Submodule.coe_smul, hu']
      funext l'
      simp only [Pi.smul_apply]
      by_cases hl : l' = Fin.last k
      · subst hl
        simp
      · simp [Pi.single_eq_of_ne hl]
  choose u hu hu' using hvec
  -- independence of the observations of `A_γ`
  have hinj : Function.Injective ((ev (fun l => (Vl l).map (ob C α)) k 0).comp Xs.subtype) := by
    intro x y hxy
    obtain ⟨x', hx'⟩ := LinearMap.mem_range.mp (hXs x.2)
    obtain ⟨y', hy'⟩ := LinearMap.mem_range.mp (hXs y.2)
    have e1 : ((ev (fun l => (Vl l).map (ob C α)) k 0).comp Xs.subtype) x = (x' : ι → K) := by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hx', ev_apply, emb_apply,
        Pi.single_eq_same]
    have e2 : ((ev (fun l => (Vl l).map (ob C α)) k 0).comp Xs.subtype) y = (y' : ι → K) := by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hy', ev_apply, emb_apply,
        Pi.single_eq_same]
    have hxy' : x' = y' := Subtype.ext (e1.symm.trans (hxy.trans e2))
    apply Subtype.ext
    rw [← hx', ← hy', hxy']
  have hindA : LinearIndependent K (fun γ => ob C α (∑ m, a γ m • g m)) :=
    li_of_basis_inj Xs bX (ev (fun l => (Vl l).map (ob C α)) k 0) hinj _ fun γ => by
      rw [ev_apply, ha γ, Pi.single_eq_same]
  have hrows := rows_of_ob C α g a hindA
  have hM := linearIndependent_block (Λ := Λ) a hrows
  have hind := ob_indep_order C hα Pf hJR hCR hcover (fun m : Mon0 × Λ => g m.1 * D m.2) hord
    Qcl hcl hQ hdist _ hM
  have hser : ∀ p : Fin n × Λ, ∑ m : Mon0 × Λ,
      (if m.2 = p.2 then a p.1 m.1 else 0) • (g m.1 * D m.2) = D p.2 * A p.1 := by
    intro p
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single p.2]
    · rw [hA p.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m0 _ => ?_
      show (if p.2 = p.2 then a p.1 m0 else 0) • (g m0 * D p.2) = D p.2 * (a p.1 m0 • g m0)
      rw [ite_eq_left rfl, mul_smul_comm, mul_comm (D p.2)]
    · intro b _ hb
      refine Finset.sum_eq_zero fun m0 _ => ?_
      show (if b = p.2 then a p.1 m0 else 0) • (g m0 * D b) = 0
      rw [ite_eq_right hb, zero_smul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have hli : LinearIndependent K (fun p : Fin n × Λ =>
      ev (fun l => (Vl l).map (ob C α)) k (Fin.last k) (u p.1 p.2)) := by
    have hcomp : (fun p : Fin n × Λ => ev (fun l => (Vl l).map (ob C α)) k (Fin.last k) (u p.1 p.2)) =
        fun p => ob C α (∑ m : Mon0 × Λ,
          (if m.2 = p.2 then a p.1 m.1 else 0) • (g m.1 * D m.2)) := by
      funext p
      rw [hser p, ev_apply, hu' p.1 p.2, Pi.single_eq_same]
    rw [hcomp]
    exact hind
  have := card_le_finrank_of_li ((act (fun o => gradedOp (fun l => (Vl l).map (ob C α)) k (T o) (hmaps o)))^[k] Xs) (fun p : Fin n × Λ => u p.1 p.2)
    (fun p => hu p.1 p.2) (ev (fun l => (Vl l).map (ob C α)) k (Fin.last k)) hli
  rw [Fintype.card_prod, Fintype.card_fin] at this
  rw [hn]
  exact this

end CandidateI.Thin.Comp
