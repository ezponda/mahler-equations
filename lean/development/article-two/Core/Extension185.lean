import Core.Return184
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace II185
open MvPolynomial
variable {K ι : Type} [Field K] [Algebra K ℂ]

private theorem term (f : ι → PowerSeries K) (φ : ℂ →ₗ[K] K) (n : ℕ)
    (d : ι →₀ ℕ) (c : ℂ) :
    PowerSeries.coeff n (aeval f (monomial d (φ c))) =
      φ (PowerSeries.coeff n (aeval (fun i => PowerSeries.map (algebraMap K ℂ) (f i))
        (monomial d c))) := by
  let g := d.prod fun i a => f i ^ a
  have eq : (d.prod fun i a => (PowerSeries.map (algebraMap K ℂ) (f i)) ^ a) =
      PowerSeries.map (algebraMap K ℂ) g := by
    simp [g,Finsupp.prod,map_prod]
  rw [aeval_monomial,aeval_monomial,eq]
  change PowerSeries.coeff n (PowerSeries.C (φ c) * g) =
    φ (PowerSeries.coeff n (PowerSeries.C c * PowerSeries.map (algebraMap K ℂ) g))
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,
    mul_comm c,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem extendAI (f : ι → PowerSeries K) (h : AlgebraicIndependent K f) :
    AlgebraicIndependent ℂ (fun i => PowerSeries.map (algebraMap K ℂ) (f i)) := by
  classical
  let g := fun i => PowerSeries.map (algebraMap K ℂ) (f i)
  suffices ker : ∀ P : MvPolynomial ι ℂ, aeval g P = 0 → P = 0 by
    intro P Q e
    exact sub_eq_zero.mp (ker (P-Q) (by rw [map_sub,sub_eq_zero]; exact e))
  intro P hp
  ext d
  change P.coeff d = 0
  by_contra ne
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero K ne
  let Q : MvPolynomial ι K := ∑ m ∈ P.support, monomial m (φ (P.coeff m))
  have hz : Q = 0 := by
    apply h
    rw [map_zero]
    ext n
    have e := congrArg (fun z => φ (PowerSeries.coeff n z)) hp
    conv_lhs at e => rw [P.as_sum]
    simp only [map_sum,map_zero] at e
    unfold Q
    rw [map_sum,map_sum]
    simp_rw [term f φ]
    exact e
  have eq : coeff d Q = φ (P.coeff d) := by
    simp [Q,coeff_sum,coeff_monomial,mem_support_iff.mpr ne]
  exact hφ (by rw [← eq,hz]; simp [])
end II185
