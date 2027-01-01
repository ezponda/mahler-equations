import AppendixA.Descent.Induction
import AppendixA.Hilbert.Additivity

/-!
# Run 163 · Theorem A.1 from Lemmas A.2, A.4 and A.6 (mult.tex 408–448)

`estimate_of` proves `A152.MultiplicityEstimate` from `KollarStatement` (through the cut
`A158.cut`), `SeparationStatement` and `CompareStatement`, by instantiating the descent
`A163.DescentData` (copy of the inherited one, universe-polymorphic) with

* varieties: primes `V ≠ ⊥` with `deg V ≤ B_{codim V} = C₀^{codim²}` (the invariant that
  excludes `E = 𝔸ⁿ`, mult.tex 436–437);
* contact `μ(V)`, finite because `y` is algebraically independent (mult.tex 75).
-/

noncomputable section

namespace A163

open MvPolynomial A152 A158 A160

universe u v

section General

variable {C : Type u} [Field C] {σ : Type v} [Fintype σ]

/-- Dimension as a natural number. -/
def dimN (V : Ideal (MvPolynomial σ C)) : ℕ := ((dim V).unbotD 0).toNat

lemma dim_eq_dimN {V : Ideal (MvPolynomial σ C)} (hV : V.IsPrime) : dim V = dimN V := by
  obtain ⟨k, hk⟩ := dim_nat hV
  simp [dimN, hk]

lemma dimN_le {V : Ideal (MvPolynomial σ C)} (hV : V.IsPrime) : dimN V ≤ Fintype.card σ := by
  have h := dim_le_of_le (bot_le : (⊥ : Ideal (MvPolynomial σ C)) ≤ V)
  rw [dim_eq_dimN hV, dim_bot, Nat.card_eq_fintype_card] at h
  exact_mod_cast h

lemma dimN_lt_of_lt {V V' : Ideal (MvPolynomial σ C)} (hV : V.IsPrime) (hV' : V'.IsPrime)
    (h : V < V') : dimN V' < dimN V := by
  have := dim_lt_of_lt hV hV' h
  rw [dim_eq_dimN hV, dim_eq_dimN hV'] at this
  exact_mod_cast this

lemma dimN_bot : dimN (⊥ : Ideal (MvPolynomial σ C)) = Fintype.card σ := by
  have h := dim_eq_dimN (inferInstance : (⊥ : Ideal (MvPolynomial σ C)).IsPrime)
  rw [dim_bot, Nat.card_eq_fintype_card] at h
  exact_mod_cast h.symm

/-- Degree as a natural number. -/
def degN (V : Ideal (MvPolynomial σ C)) : ℕ := ⌊deg V⌋₊

lemma deg_eq_degN {V : Ideal (MvPolynomial σ C)} (hV : V.IsPrime) : deg V = degN V := by
  obtain ⟨k, -, hk⟩ := deg_nat hV.ne_top
  simp [degN, hk]

lemma one_le_degN {V : Ideal (MvPolynomial σ C)} (hV : V.IsPrime) : 1 ≤ degN V := by
  obtain ⟨k, hk1, hk⟩ := deg_nat hV.ne_top
  simp [degN, hk, hk1]

end General

section Setting

variable {E : Type u} [Field E] [IsAlgClosed E]

omit [IsAlgClosed E] in
/-- `μ` is finite off the ambient space when `y` is algebraically independent. -/
lemma mu_ne_top {t : ℕ} {y : Fin t → PowerSeries E}
    (hy : ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0)
    {V : Ideal (MvPolynomial (Option (Fin t)) E)} (hV : V ≠ ⊥) : mu (arcOf y) V ≠ ⊤ := by
  obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ne_top_of_le_ne_top ?_ (mu_le_nu (arcOf y) hQ)
  rw [Ne, nu, PowerSeries.order_eq_top]
  exact hy Q hQ0

/-- A point has contact at most `1`: it lies on some `x = a` (mult.tex 75–78). -/
lemma mu_le_one_of_dimN_zero {t : ℕ} (y : Fin t → PowerSeries E)
    {V : Ideal (MvPolynomial (Option (Fin t)) E)} (hV : V.IsPrime) (h0 : dimN V = 0) :
    mu (arcOf y) V ≤ 1 := by
  have hmax : V.IsMaximal := by
    obtain ⟨M, hM, hVM⟩ := Ideal.exists_le_maximal V hV.ne_top
    rcases hVM.lt_or_eq with hlt | heq
    · have := dimN_lt_of_lt hV hM.isPrime hlt; omega
    · exact heq ▸ hM
  obtain ⟨a, ha⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (K := E)).1 hmax
  have hmem : X none - MvPolynomial.C (a none) ∈ V := by
    rw [ha, mem_vanishingIdeal_singleton_iff]; simp
  refine (mu_le_nu (arcOf y) hmem).trans ?_
  unfold nu
  apply PowerSeries.order_le
  simp [arcOf, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C]

end Setting

end A163
