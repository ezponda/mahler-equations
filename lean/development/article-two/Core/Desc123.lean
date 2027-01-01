import Core.Degree122
import Mathlib.RingTheory.MvPowerSeries.Trunc
noncomputable section
namespace II123
open MvPowerSeries II122
variable {K R k I : Type} [Field K] [CommRing R] [Field k]
theorem descend (f : R →+* K) (hf : Function.Injective f) (g : R →+* k)
    {d : ℕ} (x : MvPowerSeries I R)
    (h : bounded MvPolynomial.coeToMvPowerSeries.ringHom d (map f x)) :
    bounded MvPolynomial.coeToMvPowerSeries.ringHom d (map g x) := by
  classical
  obtain ⟨P,e,b⟩ := h
  change (P : MvPowerSeries I K) = map f x at e
  have vanish (i) (hi : i ∉ P.support) : coeff i x = 0 := by
    apply hf
    rw [map_zero,← coeff_map,← e,MvPolynomial.coeff_coe]
    exact MvPolynomial.notMem_support_iff.mp hi
  refine ⟨truncFinset k P.support (map g x),?_,?_⟩
  · rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    ext i
    rw [MvPolynomial.coeff_coe]
    by_cases hi : i ∈ P.support
    · exact coeff_truncFinset_of_mem _ hi
    · rw [coeff_truncFinset_eq_zero _ hi,coeff_map,vanish i hi,map_zero]
  · apply le_trans _ b
    apply Finset.sup_le
    intro i hi
    apply MvPolynomial.le_totalDegree
    by_contra hn
    exact MvPolynomial.mem_support_iff.mp hi (coeff_truncFinset_eq_zero _ hn)
theorem reduce [CharZero K] (f : R →+* K) (hf : Function.Injective f) (g : R →+* k)
    {p : ℕ} [Fact p.Prime] (z : WittVector p (MvPowerSeries I R))
    (D : MvPolynomial I R) {d e N : ℕ} (a : (MvPolynomial.map f D).totalDegree ≤ d)
    (h : ∀ s < N, bounded MvPolynomial.coeToMvPowerSeries.ringHom (d+e)
      (map f ((D : MvPowerSeries I R) * WittVector.ghostComponent s z))) :
    ∀ s < N, bounded MvPolynomial.coeToMvPowerSeries.ringHom ((d+e)*p^N)
      (map g (D : MvPowerSeries I R) ^ (p^N) * (WittVector.map (map g) z).coeff s) := by
  have E : MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.map f D) =
      map f (D : MvPowerSeries I R) := by
    ext i
    simp [MvPolynomial.coeff_coe,MvPolynomial.coeff_map]
  intro s hs
  rw [WittVector.map_coeff,← map_pow,← map_mul]
  apply descend f hf
  rw [map_mul,map_pow,← E,← WittVector.map_coeff]
  apply common _ _ _ a _ s hs
  intro i hi
  specialize h i hi
  rw [map_mul,← E] at h
  simpa only [II118.formula,II118.lowerSum,map_add,map_sum,map_mul,map_pow,map_natCast,WittVector.map_coeff] using h
