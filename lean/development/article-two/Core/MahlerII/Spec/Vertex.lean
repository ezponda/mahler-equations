/-
The vertex criterion (proof of Theorem A, specialization.tex 211–228; also the diagonal
blocks in Corollary 6.3 `profiles:loss`, profiles.tex 69–81): a strictly exposed vertex gives
each maximizing row a private column, so the one-step transport has full row rank.

Faithfulness. Labels `n` and letters `d` are written additively, as exponent vectors
`ν(n)`, `ν(d)` in a cancellative commutative monoid `M` (the paper's multiplicative labels
become additive via prime factorization). The exposing functional is an additive map
`λ : M → ℝ` with `λ d₀ > λ e` for every other letter `e`. One step sends row `n` to
`Σ_e a(n,e) e_{n+e}`. This is the scalar (`j = r = s = 0`) block; the paper's derivative
blocks are lower triangular with the same diagonal and are not formalized here.
-/
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace MahlerII.Spec

variable {M : Type*} [AddCancelCommMonoid M] {K : Type*} [Field K]

/-- A strictly exposed letter gives a private column: if `n'` maximizes `λ` on the active
labels, `n' + d₀` is reached only from `n'` by `d₀`. -/
lemma private_column (lam : M →+ ℝ) (letters : Finset M) (d₀ : M)
    (hexp : ∀ e ∈ letters, e ≠ d₀ → lam e < lam d₀) (act : Finset M) (n' : M)
    (hmax : ∀ n ∈ act, lam n ≤ lam n') (n e : M) (hn : n ∈ act) (he : e ∈ letters)
    (h : n + e = n' + d₀) : n = n' ∧ e = d₀ := by
  have h1 := congrArg lam h
  simp only [map_add] at h1
  have hn' := hmax n hn
  by_cases hed : e = d₀
  · subst hed; exact ⟨add_right_cancel h, rfl⟩
  · have := hexp e he hed; linarith

/-- **Full row rank of one transport step** under a strictly exposed vertex `d₀` whose
weight is nonzero at every label. -/
theorem rows_linearIndependent (lam : M →+ ℝ) (letters : Finset M) (d₀ : M) (hd₀ : d₀ ∈ letters)
    (hexp : ∀ e ∈ letters, e ≠ d₀ → lam e < lam d₀) (S : Finset M) (a : M → M → K)
    (hdiag : ∀ n ∈ S, a n d₀ ≠ 0) :
    LinearIndependent K (fun n : S => ∑ e ∈ letters, Finsupp.single ((n : M) + e) (a n e)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  set act : Finset M := (s.filter fun j => g j ≠ 0).image Subtype.val with hact
  have hne : act.Nonempty := ⟨i, Finset.mem_image.2 ⟨i, by simp [hi, hgi], rfl⟩⟩
  obtain ⟨n', hn'act, hmax⟩ := Finset.exists_max_image act lam hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn'act
  have hjs : j ∈ s := (Finset.mem_filter.1 hj).1
  have hgj : g j ≠ 0 := (Finset.mem_filter.1 hj).2
  have hev : (∑ i ∈ s, g i • ∑ e ∈ letters, Finsupp.single ((i : M) + e) (a i e))
      ((j : M) + d₀) = 0 := by rw [hsum]; rfl
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hev
  rw [Finset.sum_eq_single j] at hev
  · rw [Finset.sum_eq_single d₀] at hev
    · simp only [Finsupp.single_eq_same] at hev
      exact mul_ne_zero hgj (hdiag j j.2) hev
    · intro e he hed
      rw [Finsupp.single_apply, if_neg]
      intro heq
      exact hed (private_column lam letters d₀ hexp act j hmax j e hn'act he heq).2
    · intro h; exact absurd hd₀ h
  · intro k hk hkj
    by_cases hgk : g k = 0
    · simp [hgk]
    · have hkact : (k : M) ∈ act := Finset.mem_image.2 ⟨k, by simp [hk, hgk], rfl⟩
      rw [Finset.sum_eq_zero, mul_zero]
      intro e he
      rw [Finsupp.single_apply, if_neg]
      intro heq
      exact hkj (Subtype.ext (private_column lam letters d₀ hexp act j hmax k e hkact he heq).1)
  · intro h; exact absurd hjs h

end MahlerII.Spec
