import Core.Gap109
noncomputable section
namespace II111
open MvPolynomial II107 II105
open scoped NumberField Classical
variable {E I : Type} [Field E] [NumberField E]
def specialize (b : E) : MvPolynomial (Option I) E →ₐ[E] MvPolynomial I E :=
  aeval (fun i => i.elim (C b) X)
section
variable [Algebra E ℂ]
theorem evalSeries (b : E) (Z : I → PowerSeries E) (v : I → ℂ)
    (h : ∀ i, atVal (algebraMap E ℂ b) (Z i) (v i)) (Q : MvPolynomial (Option I) E) :
    atVal (algebraMap E ℂ b) (germ Z Q)
      (eval₂Hom (algebraMap E ℂ) v (specialize b Q)) := by
  have x : atVal (algebraMap E ℂ b) (PowerSeries.X : PowerSeries E) (algebraMap E ℂ b) := by
    simpa using (atVal.poly b Polynomial.X)
  unfold germ specialize
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,MvPolynomial.algebraMap_eq,eval₂Hom_C]
    exact valC _ _
  | add p q hp hq => rw [map_add,map_add,map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X]
    apply hp.mul
    cases i with
    | none => simpa using x
    | some i => simpa using h i
theorem valPow {x y : ℂ} {F : PowerSeries E} (h : atVal x F y) (d : ℕ) :
    atVal x (F^d) (y^d) := by
  induction d with
  | zero => simpa using valC x (1:E)
  | succ d ih => rw [pow_succ,pow_succ];exact ih.mul h
end

theorem vanishes (σ : E →+* ℂ) (α : E) (G d : ℕ) (Z : I → PowerSeries E)
    (F : PowerSeries E) (Q : MvPolynomial (Option I) E) (W : MvPolynomial I (𝓞 E))
    (hf : Summable (fun n => σ (PowerSeries.coeff n F) * (σ α ^ G)^n))
    (hz : ∀ i, Summable (fun n => σ (PowerSeries.coeff n (Z i)) * (σ α ^ G)^n))
    (hw : eval₂ (σ.comp (algebraMap (𝓞 E) E)) (fun i => sumValue σ (σ α ^ G) (Z i)) W = 0)
    (div : MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^G) Q) :
    sumValue σ (σ α ^ G) (F^d * germ Z Q) = 0 := by
  letI : Algebra E ℂ := σ.toAlgebra
  let v := fun i => sumValue σ (σ α ^ G) (Z i)
  have f : atVal (σ α ^ G) F (sumValue σ (σ α ^ G) F) := ⟨hf.norm,rfl⟩
  have z (i : I) : atVal (algebraMap E ℂ (α^G)) (Z i) (v i) := by
    rw [map_pow];exact ⟨(hz i).norm,rfl⟩
  have a := evalSeries (α^G) Z v z Q
  rw [map_pow] at a
  obtain ⟨R,e⟩ := div
  rw [e,map_mul] at a
  have zero : eval₂Hom (algebraMap E ℂ) v (MvPolynomial.map (algebraMap (𝓞 E) E) W) = 0 := by
    change eval₂ σ v _ = 0
    rw [eval₂_map];exact hw
  rw [zero,zero_mul] at a
  exact ((valPow f d).mul a).2.trans (mul_zero _)
