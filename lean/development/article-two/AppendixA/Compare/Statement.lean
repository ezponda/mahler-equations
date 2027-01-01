import AppendixA.Compare.Finite

/-!
# Run 167 · Lemma A.2 (`mult:compare`, mult.tex 99–168) in the locked statement

`compareStatement`: the locked `A152.CompareStatement` for an algebraically closed field.
Inputs: `comp_props` (components of `u⁻¹V`, mult.tex 111–126), `mu_le_mu_W` (orders, 148–159),
`dimN_le_W` (finiteness, 129–136), `hilb_W_le` (degree, 140–146), `exists_comp_notMem`
(choice of `U`, 161–167). No hypothesis beyond the printed ones.
-/

noncomputable section

namespace A167

open MvPolynomial A152 A158 A160 A163

universe u

theorem compareStatement (E : Type u) [Field E] [IsAlgClosed E] : CompareStatement E := by
  intro q t Δ y d num hq2 hq _ hΔ hy hfs V hV hV0 hμ
  obtain ⟨hq0, hd0, -, hXd, hnum, hfin⟩ := hfs
  have hd : d ≠ 0 := fun h => hd0 (by rw [h, Polynomial.coeff_zero])
  have hdΔ : d.natDegree + 1 ≤ Δ := by rw [← Polynomial.natDegree_X_mul hd]; exact hXd
  have hynum : ∀ j, aeval (arcS q (by omega) y) (num j) = (d : PowerSeries E) * y j :=
    fun j => ((hnum j).2).symm
  exact compare_of_dim hq2 hq (by omega) hy hd0 hdΔ num (fun j => (hnum j).1) hynum hV0 hμ
    (fun U hU => dimN_le_W U d num (fun p hp => dS_notMem (by omega) hq hμ hU hp) hfin)

end A167
