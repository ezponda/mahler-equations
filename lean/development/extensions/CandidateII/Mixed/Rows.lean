import Common.Degree
import Mathlib

/-!
# Linear rows in independent variables (Article II, Lemma `main:affine`, row form)

`algebraicIndependent_of_rows`: values given by linearly independent, finitely
supported rows in algebraically independent variables are algebraically
independent. This is Lemma `main:affine` (full row rank) for infinite families,
reduced to the finite statement `AffineElimination.independent_of_rows`.

`terminal_column`: the triangular argument of "Return to the given lists"
in the proof of Theorem `mixed:weights`, in the integral domain of formal
dilations. If `Σ_{i ≥ j} G_i P_{ij} = 0` for every `j` and every diagonal
`P_{ii}` is nonzero, then all `G_i` vanish.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Finset

section Rows
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem algebraicIndependent_of_rows {ι κ : Type*} {X : κ → L} (hX : AlgebraicIndependent K X)
    (ρ : ι → κ →₀ K) (hρ : LinearIndependent K ρ) (y : ι → L)
    (hy : ∀ i, y i = Finsupp.linearCombination K X (ρ i)) :
    AlgebraicIndependent K y := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  have : Fintype t := ht.fintype
  let S : Finset κ := ht.toFinset.biUnion (fun i => (ρ i).support)
  have hsub : ∀ i : t, (ρ i).support ⊆ S := fun i =>
    Finset.subset_biUnion_of_mem (fun i => (ρ i).support) (ht.mem_toFinset.mpr i.2)
  let N : Matrix t S K := fun i j => ρ i j
  have hXS : AlgebraicIndependent K (fun j : S => X j) := hX.comp _ Subtype.val_injective
  have hN : LinearIndependent K N.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ i, c i • ρ i = 0 := by
      ext k
      rw [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hk : k ∈ S
      · have h1 := congrFun hc ⟨k, hk⟩
        rw [Finset.sum_apply, Pi.zero_apply] at h1
        simpa [N, Matrix.row] using h1
      · apply Finset.sum_eq_zero
        intro i _
        rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (fun h => hk (hsub i h)),
          smul_zero]
    exact Fintype.linearIndependent_iff.mp (hρ.comp _ Subtype.val_injective) c h0
  have h := AffineElimination.independent_of_rows (E := K) N 0 hXS hN
  convert h using 1
  funext i
  rw [AffineElimination.observe_sum, hy, Finsupp.linearCombination_apply, Pi.zero_apply,
    map_zero, zero_add,
    Finsupp.sum_of_support_subset (ρ i) (hsub i) (fun k a => a • X k) (fun _ _ => zero_smul K _),
    ← Finset.sum_coe_sort S]
  simp [N, Algebra.smul_def]

end Rows

section Terminal
variable {R : Type*} [CommRing R] [IsDomain R]

/-- The terminal-column argument, by downward induction on `j`. -/
theorem terminal_column {r : ℕ} (G : ℕ → R) (P : ℕ → ℕ → R)
    (hdiag : ∀ i < r, P i i ≠ 0)
    (h : ∀ j < r, ∑ i ∈ Finset.Ico j r, G i * P i j = 0) :
    ∀ i < r, G i = 0 := by
  have key : ∀ k, ∀ i, r ≤ i + k + 1 → i < r → G i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi hir
      have hi' : i + 1 = r := by omega
      have h1 := h i hir
      rw [show Finset.Ico i r = {i} by
        rw [← hi', Nat.Ico_succ_singleton], Finset.sum_singleton] at h1
      exact (mul_eq_zero.mp h1).resolve_right (hdiag i hir)
    | succ k ih =>
      intro i hi hir
      have h1 := h i hir
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.mpr ⟨le_rfl, hir⟩)] at h1
      · exact (mul_eq_zero.mp h1).resolve_right (hdiag i hir)
      · intro b hb hbi
        have hb' := Finset.mem_Ico.mp hb
        rw [ih b (by omega) hb'.2, zero_mul]
  intro i hi
  exact key r i (by omega) hi

end Terminal

end CandidateII.Mixed
