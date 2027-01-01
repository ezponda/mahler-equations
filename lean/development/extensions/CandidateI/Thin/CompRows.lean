import CandidateI.Thin.CompIndep

/-!
# Lemma `thincomp`(iii): the polynomial `P_Φ` is nonzero

Article I-R9, proof of Lemma `thincomp`(iii) (`paper/thin.tex`): "The polynomial `P_Φ` is nonzero:
the coefficient of a monomial in the difference variables is `Σ_γ c_γ A_γ`, which is nonzero as a
series when some `c_γ ≠ 0`, since its observation `Σ_γ c_γ x_γ` is nonzero."

* `rows_of_ob`: if `A_γ = Σ_m a_γ(m) g_m` and the observations `ob(A_γ)` are independent, the
  coefficient rows `a_γ` are independent.
* `linearIndependent_block`: the rows of the series `A_γ D^λ` in the monomials `g_m D^{λ'}`
  (block diagonal in `λ`) are then independent; this is `P_Φ ≠ 0` for every nontrivial
  combination `Φ`, the input `hM` of `ob_indep_order`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries Finset

variable {K : Type*} [Field K] {ι : Type*}

theorem rows_of_ob (C : ι → Finset ℕ) (α : K) {Γ Mon0 : Type*} [Fintype Γ] [Fintype Mon0]
    (g : Mon0 → K⟦X⟧) (a : Γ → Mon0 → K)
    (hind : LinearIndependent K (fun γ => ob C α (∑ m, a γ m • g m))) :
    LinearIndependent K a := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  apply hind c
  have h1 : ∑ γ, c γ • ∑ m, a γ m • g m = ∑ m, (∑ γ, c γ • a γ) m • g m := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Finset.sum_smul,
      mul_smul]
    exact Finset.sum_comm
  have h2 : ∑ γ, c γ • ob C α (∑ m, a γ m • g m) = ob C α (∑ γ, c γ • ∑ m, a γ m • g m) := by
    rw [map_sum]
    simp only [map_smul]
  rw [h2, h1, hc]
  simp

theorem linearIndependent_block {Γ Λ Mon0 : Type*} [Fintype Γ] [Fintype Λ] [DecidableEq Λ]
    (a : Γ → Mon0 → K) (ha : LinearIndependent K a) :
    LinearIndependent K
      (fun p : Γ × Λ => fun m : Mon0 × Λ => if m.2 = p.2 then a p.1 m.1 else 0) := by
  rw [Fintype.linearIndependent_iff] at ha ⊢
  intro g hg p
  have key : ∑ γ, g (γ, p.2) • a γ = 0 := by
    funext m0
    have h := congrFun hg (m0, p.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_prod_type] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  exact ha (fun γ => g (γ, p.2)) key p.1

end CandidateI.Thin.Comp
