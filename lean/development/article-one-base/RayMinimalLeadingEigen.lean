import RayTriangularLeadingTerm
import RayLaurentMinimalRelation
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! A least leading monomial replaces the principal-ideal requirement
in the functional one-base argument. -/
namespace ArticleI.Manuscript

open MvPolynomial HahnSeries
open scoped BigOperators MonomialOrder

set_option autoImplicit false
set_option maxHeartbeats 4600000

theorem rayMinimalLeadingEigen {K F S : Type} [Field K] [Field F] [Fintype S]
    (q : ℕ) (hq : 2 ≤ q) (j : K →+* F) (ι : F →+* K⟦ℤ⟧) (σ : F →+* F)
    (commute : ι.comp σ = (rayLaurentDilation K q hq).comp ι)
    (B : Matrix S S K) (b : S → F) (f : S → K⟦ℤ⟧)
    (step : ∀ i, rayLaurentDilation K q hq (f i) = ι (b i) + ∑ k, ι ((B.map j) i k) * f k)
    (m : MonomialOrder S)
    (lead : ∀ i, m.degree (C (b i) + ∑ k, C ((B.map j) i k) * X k) = Finsupp.single i 1)
    (lc : ∀ i, m.leadingCoeff (C (b i) + ∑ k, C ((B.map j) i k) * X k) = j (B i i))
    (diagonal : ∀ i, B i i ≠ 0)
    (P : MvPolynomial S F) (pn : P ≠ 0) (root : eval₂Hom ι f P = 0)
    (normal : m.leadingCoeff P = 1)
    (minimal : ∀ Q : MvPolynomial S F, Q ≠ 0 → eval₂Hom ι f Q = 0 →
      m.degree P ≼[m] m.degree Q) :
    raySemilinearAffine σ (B.map j) b P = C (j (∏ i, B i i ^ (m.degree P) i)) * P := by
  classical
  let T := raySemilinearAffine σ (B.map j) b
  let δ := rayLaurentDilation K q hq
  let d := m.degree P
  let eigenvalue : K := ∏ i, B i i ^ d i
  have eigenvaluen : eigenvalue ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (diagonal i)
  have both := rayLeadingTermOfSubstitution m σ _ lead (fun i => j (B i i)) lc
    (fun i => (map_ne_zero j).mpr (diagonal i)) P pn
  change m.degree (T P) = d ∧ m.leadingCoeff (T P) = _ at both
  have term : m.leadingCoeff (T P) = j eigenvalue := by
    rw [both.2, normal, map_one, one_mul, map_prod]
    exact Finset.prod_congr rfl fun i _ => (map_pow j (B i i) _).symm
  let cP := C (j eigenvalue) * P
  have cp : C (j eigenvalue) ≠ (0 : MvPolynomial S F) := by simp [eigenvaluen]
  have cdeg : m.degree cP = d := by rw [m.degree_mul cp pn, m.degree_C, zero_add]
  have clc : m.leadingCoeff cP = j eigenvalue := by rw [m.leadingCoeff_mul, m.leadingCoeff_C, normal, mul_one]
  have relation : eval₂Hom ι f (T P - cP) = 0 := by
    have transported := DFunLike.congr_fun (raySemilinearAffine_eval σ δ ι commute (B.map j) b f step) P
    change eval₂Hom ι f (T P) = δ (eval₂Hom ι f P) at transported
    rw [map_sub, transported, root, map_zero]
    change 0 - (eval₂Hom ι f) (C (j eigenvalue) * P) = 0
    rw [map_mul, root, mul_zero, sub_zero]
  change T P = cP
  by_contra ne
  have lower := minimal (T P-cP) (sub_ne_zero.mpr ne) relation
  have upper : m.degree (T P-cP) ≼[m] d := by
    simpa only [both.1, cdeg, sup_idem] using (m.degree_sub_le (f := T P) (g := cP))
  have deg : m.degree (T P-cP) = d := m.toSyn.injective (le_antisymm upper lower)
  have nz : (T P-cP).coeff d ≠ 0 := by
    rw [← deg, ← MonomialOrder.leadingCoeff]
    exact (m.leadingCoeff_eq_zero_iff).not.mpr (sub_ne_zero.mpr ne)
  have tValue : (T P).coeff d = j eigenvalue := by
    rw [← both.1]
    exact term
  have pValue : cP.coeff d = j eigenvalue := by
    rw [← cdeg]
    exact clc
  exact nz (by rw [MvPolynomial.coeff_sub, tValue, pValue, sub_self])

end ArticleI.Manuscript
