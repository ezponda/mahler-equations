import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

namespace I4Descenso.Rotation
open PowerSeries MvPolynomial
open scoped ComplexConjugate
noncomputable section

variable {F I : Type*} [Field F]

def evalSeries (φ : F →+* ℂ) (f : PowerSeries F) (z : ℂ) :=
  ∑' n : ℕ, φ (PowerSeries.coeff n f) * z^n

theorem evalSeries_rescale (φ : F →+* ℂ) (a : F) (f : PowerSeries F) (z : ℂ) :
    evalSeries φ (rescale a f) z = evalSeries φ f (φ a*z) := by
  unfold evalSeries
  congr 1
  funext n
  simp only [coeff_rescale,map_mul,map_pow,mul_pow]
  ac_rfl

theorem evalSeries_map (φ : F →+* ℂ) (τ : F →+* F) (f : PowerSeries F) (z : ℂ) :
    evalSeries φ (PowerSeries.map τ f) z = evalSeries (φ.comp τ) f z := by
  simp only [evalSeries,PowerSeries.coeff_map,RingHom.comp_apply]

theorem evalSeries_conj (φ : F →+* ℂ) (f : PowerSeries F) (z : ℂ) :
    conj (evalSeries φ f z) = evalSeries ((starRingEnd ℂ).comp φ) f (conj z) := by
  simp only [evalSeries,Complex.conj_tsum,map_mul,map_pow,RingHom.comp_apply]

theorem summable_rescale (φ : F →+* ℂ) (a : F) (f : PowerSeries F) (z : ℂ) :
    Summable (fun n : ℕ => ‖φ (PowerSeries.coeff n (rescale a f)) * z^n‖) ↔
      Summable (fun n : ℕ => ‖φ (PowerSeries.coeff n f) * (φ a*z)^n‖) := by
  have eq (n : ℕ) : φ (PowerSeries.coeff n (rescale a f)) * z^n =
      φ (PowerSeries.coeff n f) * (φ a*z)^n := by
    simp only [coeff_rescale,map_mul,map_pow,mul_pow]
    ac_rfl
  simp only [eq]

theorem summable_conjugate (φ : F →+* ℂ) (f : PowerSeries F) (z : ℂ) :
    Summable (fun n : ℕ => ‖((starRingEnd ℂ).comp φ) (PowerSeries.coeff n f) * (conj z)^n‖) ↔
      Summable (fun n : ℕ => ‖φ (PowerSeries.coeff n f) * z^n‖) := by
  simp only [RingHom.comp_apply,← map_pow (starRingEnd ℂ),← map_mul (starRingEnd ℂ),
    Complex.norm_conj]

/-- Algebraic independence with the coefficient inclusion written explicitly. -/
def independentAt (φ : F →+* ℂ) (x : I → ℂ) :=
  ∀ P : MvPolynomial I F, MvPolynomial.eval₂ φ x P = 0 → P = 0

theorem independentAt_iff (φ : F →+* ℂ) (x : I → ℂ) :
    independentAt φ x ↔ let _ := φ.toAlgebra; AlgebraicIndependent F x := by
  let _ := φ.toAlgebra
  exact algebraicIndependent_iff.symm

theorem independentAt_conjugate (φ : F →+* ℂ) (x : I → ℂ) :
    independentAt ((starRingEnd ℂ).comp φ) (fun i => conj (x i)) ↔ independentAt φ x := by
  have read (P : MvPolynomial I F) :
      MvPolynomial.eval₂ ((starRingEnd ℂ).comp φ) (fun i => conj (x i)) P =
        conj (MvPolynomial.eval₂ φ x P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp [hf,hg]
    | mul_X f i hf => simp [hf]
  constructor <;> intro H P zero
  · apply H P
    rw [read,zero,map_zero]
  · apply H P
    rw [read] at zero
    exact (map_eq_zero_iff (starRingEnd ℂ) star_injective).mp zero

theorem independentAt_coefficients (φ : F →+* ℂ) (τ : F ≃+* F) (x : I → ℂ) :
    independentAt (φ.comp τ.toRingHom) x ↔ independentAt φ x := by
  have read (P : MvPolynomial I F) :
      MvPolynomial.eval₂ φ x (MvPolynomial.map τ.toRingHom P) =
        MvPolynomial.eval₂ (φ.comp τ.toRingHom) x P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp
    | mul_X f i hf => simp
  constructor
  · intro H P zero
    obtain ⟨Q,rfl⟩ := MvPolynomial.map_surjective τ.toRingHom τ.surjective P
    rw [read] at zero
    simp [H Q zero]
  · intro H P zero
    rw [← read] at zero
    exact (map_eq_zero_iff _ (MvPolynomial.map_injective τ.toRingHom τ.injective)).mp (H _ zero)

end
end I4Descenso.Rotation
