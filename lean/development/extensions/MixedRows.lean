import Mathlib

/-!
# The terminal column of the mixed rows (Paper II, return to the given lists)

Indices start at zero as in MixedChain. The rows have already been grouped
by symbol, and their scalar weights at distinct labels are collected into
one polynomial per row. Only the diagonal product requires distinct symbols.
The exponent encoding of labels is a parameter, injective on each label set.
-/

set_option autoImplicit false

namespace BetaII.MixedRows

open Finset

section Triangular

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Coefficient of the j-th chain entry after summing the weighted rows. -/
def column (s : Finset ℕ) (T c : ℕ → R) (j : ℕ) : R :=
  ∑ i ∈ s, if j ≤ i then c i * (∏ h ∈ range j, (T i - T h)) else 0

/-- At the last active row the only contributing term is the diagonal. -/
theorem terminalAt (s : Finset ℕ) (T c : ℕ → R) (hT : Function.Injective T)
    (i : ℕ) (hi : i ∈ s) (hc : c i ≠ 0)
    (last : ∀ a ∈ s, c a ≠ 0 → a ≤ i) :
    column s T c i = c i * (∏ h ∈ range i, (T i - T h)) ∧
      column s T c i ≠ 0 := by
  have eq : column s T c i = c i * (∏ h ∈ range i, (T i - T h)) := by
    unfold column
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro a ha hai
      by_cases h : i ≤ a
      · have hz : c a = 0 := by
          by_contra hn
          exact hai (le_antisymm (last a ha hn) h)
        simp [hz]
      · simp [h]
  refine ⟨eq, ?_⟩
  rw [eq]
  refine mul_ne_zero hc (prod_ne_zero_iff.mpr ?_)
  intro h hh
  exact sub_ne_zero.mpr (fun e => (Nat.ne_of_lt (mem_range.mp hh)) (hT e).symm)

/-- A nonzero family of row weights has a last active index and a nonzero
column there, even when the finite set of row indices has gaps. -/
theorem terminal (s : Finset ℕ) (T c : ℕ → R) (hT : Function.Injective T)
    (active : ∃ a ∈ s, c a ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 ∧ (∀ a ∈ s, c a ≠ 0 → a ≤ i) ∧
      column s T c i = c i * (∏ h ∈ range i, (T i - T h)) ∧
      column s T c i ≠ 0 := by
  classical
  let A := s.filter (fun a => c a ≠ 0)
  obtain ⟨a, ha, hca⟩ := active
  have hA : A.Nonempty := ⟨a, mem_filter.mpr ⟨ha, hca⟩⟩
  let i := A.max' hA
  have hi : i ∈ A := A.max'_mem hA
  obtain ⟨his, hci⟩ := mem_filter.mp hi
  have last : ∀ b ∈ s, c b ≠ 0 → b ≤ i := by
    intro b hb hcb
    exact A.le_max' b (mem_filter.mpr ⟨hb, hcb⟩)
  exact ⟨i, his, hci, last, terminalAt s T c hT i his hci last⟩

end Triangular

section Labels

variable {σ K : Type*} [CommRing K]

/-- Sum of the weighted dilation monomials for a single symbol. -/
noncomputable def weight (e : ℕ → σ →₀ ℕ) (L : Finset ℕ) (w : ℕ → K) :
    MvPolynomial σ K :=
  ∑ n ∈ L, MvPolynomial.monomial (e n) (w n)

/-- Reading one coefficient recovers the scalar for that label. -/
theorem readWeight (e : ℕ → σ →₀ ℕ) (L : Finset ℕ) (w : ℕ → K)
    (he : Set.InjOn e (↑L : Set ℕ)) (n : ℕ) (hn : n ∈ L) :
    (weight e L w).coeff (e n) = w n := by
  classical
  unfold weight
  rw [MvPolynomial.coeff_sum, sum_eq_single_of_mem n hn]
  · simp [MvPolynomial.coeff_monomial]
  · intro m hm hmn
    have hne : e m ≠ e n := fun h => hmn (he hm hn h)
    simp [MvPolynomial.coeff_monomial, hne]

/-- A nontrivial scalar combination of labelled rows survives in a chain
column. The labels need only be distinguished within each row. -/
theorem polynomialTerminal [IsDomain K] (s : Finset ℕ)
    (T : ℕ → MvPolynomial σ K) (hT : Function.Injective T)
    (e : ℕ → σ →₀ ℕ) (L : ℕ → Finset ℕ) (w : ℕ → ℕ → K)
    (he : ∀ i ∈ s, Set.InjOn e (↑(L i) : Set ℕ))
    (active : ∃ i ∈ s, ∃ n ∈ L i, w i n ≠ 0) :
    let c := fun i => weight e (L i) (w i)
    ∃ i ∈ s, c i ≠ 0 ∧ (∀ a ∈ s, c a ≠ 0 → a ≤ i) ∧
      column s T c i = c i * (∏ h ∈ range i, (T i - T h)) ∧
      column s T c i ≠ 0 := by
  obtain ⟨i, hi, n, hn, hw⟩ := active
  refine terminal s T (fun j => weight e (L j) (w j)) hT ⟨i, hi, ?_⟩
  change weight e (L i) (w i) ≠ 0
  intro hz
  have h := readWeight e (L i) (w i) (he i hi) n hn
  rw [hz] at h
  exact hw h.symm

end Labels

/-- Multiplication by a unit modulo q preserves admissible labels,
including for composite q. -/
theorem admissible_mul {q d n : ℕ} (hd : Nat.Coprime q d) (hn : ¬ q ∣ n) :
    ¬ q ∣ d * n :=
  fun h => hn (hd.dvd_of_dvd_mul_left h)

end BetaII.MixedRows
