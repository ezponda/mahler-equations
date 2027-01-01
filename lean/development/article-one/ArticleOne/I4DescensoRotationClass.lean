import ArticleOne.I4DescensoRotationEval
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace I4Descenso.Rotation
open PowerSeries Polynomial
noncomputable section

variable {F I : Type*} [Field F]

def rational (F : Type*) [Field F] : Submodule F (PowerSeries F) where
  carrier := {f | ∃ N D : F[X], D.eval 0 ≠ 0 ∧ (D : PowerSeries F)*f = N}
  zero_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    rintro f g ⟨N,D,hD,hf⟩ ⟨M,E,hE,hg⟩
    refine ⟨E*N+D*M,D*E,by rw [eval_mul]; exact mul_ne_zero hD hE,?_⟩
    rw [coe_mul,mul_add,coe_add,coe_mul,coe_mul,← hf,← hg]
    ring
  smul_mem' := by
    rintro c f ⟨N,D,hD,hf⟩
    refine ⟨Polynomial.C c*N,D,hD,?_⟩
    rw [PowerSeries.smul_eq_C_mul,coe_mul,coe_C,← hf]
    ring

abbrev Classes (F : Type*) [Field F] := PowerSeries F ⧸ rational F
def cl : PowerSeries F →ₗ[F] Classes F := (rational F).mkQ

theorem rescalePolynomial (a : F) (N : Polynomial F) :
    rescale a (N : PowerSeries F) = (N.comp (Polynomial.C a*Polynomial.X) : PowerSeries F) := by
  have c (b : F) : rescale a (PowerSeries.C b) = PowerSeries.C b := by
    apply PowerSeries.ext
    intro n
    by_cases h : n = 0 <;> simp [coeff_rescale,PowerSeries.coeff_C,h]
  induction N using Polynomial.induction_on' with
  | add f k h e => rw [Polynomial.coe_add,map_add,h,e,Polynomial.add_comp,Polynomial.coe_add]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.pow_comp,Polynomial.X_comp,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,map_mul,map_pow,c,rescale_X,
      Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_mul,
      Polynomial.coe_C,Polynomial.coe_X]

theorem rescaleRational (a : F) {f : PowerSeries F} (h : f ∈ rational F) :
    rescale a f ∈ rational F := by
  obtain ⟨N,D,hD,eq⟩ := h
  let L := Polynomial.C a*Polynomial.X
  refine ⟨N.comp L,D.comp L,by simpa [L,Polynomial.eval_comp] using hD,?_⟩
  unfold L
  rw [← rescalePolynomial,← rescalePolynomial,← eq,map_mul]

def dilate (d : ℕ) (f : PowerSeries F) : PowerSeries F :=
  PowerSeries.mk fun n => if d ∣ n then PowerSeries.coeff (n/d) f else 0

theorem rescaleDilate {d : ℕ} (dp : 0 < d) (a : F) (f : PowerSeries F) :
    rescale a (dilate d f) = dilate d (rescale (a^d) f) := by
  ext n
  by_cases hn : d ∣ n
  · obtain ⟨j,rfl⟩ := hn
    simp [dilate,coeff_rescale,Nat.mul_div_cancel_left _ dp,pow_mul]
  · simp [dilate,coeff_rescale,hn]

def rescaleLinear (a : F) : PowerSeries F →ₗ[F] PowerSeries F where
  toFun := rescale a
  map_add' := map_add _
  map_smul' c f := by
    apply PowerSeries.ext
    intro n
    simp [coeff_rescale,mul_left_comm]

def rescaleClass (a : F) : Classes F →ₗ[F] Classes F :=
  (rational F).mapQ (rational F) (rescaleLinear a) (fun _ h => rescaleRational a h)

theorem rescaleClass_apply (a : F) (f : PowerSeries F) :
    rescaleClass a (cl f) = cl (rescale a f) := rfl

theorem rescaleInverse (a : F) (nz : a ≠ 0) (f : PowerSeries F) :
    rescale a⁻¹ (rescale a f) = f := by
  rw [rescale_rescale,mul_inv_cancel₀ nz,rescale_one]
  rfl

theorem rescaleClass_leftInverse (a : F) (nz : a ≠ 0) :
    Function.LeftInverse (rescaleClass a⁻¹) (rescaleClass a) := by
  intro x
  obtain ⟨f,rfl⟩ := (rational F).mkQ_surjective x
  change rescaleClass a⁻¹ (rescaleClass a (cl f)) = cl f
  rw [rescaleClass_apply,rescaleClass_apply,rescaleInverse a nz]

def rescaleClassEquiv (a : F) (nz : a ≠ 0) : Classes F ≃ₗ[F] Classes F :=
  { rescaleClass a with
    invFun := rescaleClass a⁻¹
    left_inv := rescaleClass_leftInverse a nz
    right_inv := by
      change Function.LeftInverse (rescaleClass a) (rescaleClass a⁻¹)
      simpa only [inv_inv] using rescaleClass_leftInverse a⁻¹ (inv_ne_zero nz) }

theorem rescaleIndependent (a : F) (nz : a ≠ 0) (f : I → PowerSeries F)
    (h : LinearIndependent F (fun i => cl (f i))) :
    LinearIndependent F (fun i => cl (rescale a (f i))) := by
  simpa only [Function.comp_def,rescaleClass_apply] using
    h.map' (rescaleClass a) (LinearMap.ker_eq_bot.mpr (rescaleClass_leftInverse a nz).injective)

theorem mapRational (τ : F →+* F) {f : PowerSeries F} (h : f ∈ rational F) :
    PowerSeries.map τ f ∈ rational F := by
  obtain ⟨N,D,hD,eq⟩ := h
  refine ⟨N.map τ,D.map τ,?_,?_⟩
  · have e := Polynomial.eval_map_apply τ (p := D) (0:F)
    rw [map_zero] at e
    rw [e]
    exact (map_ne_zero τ).mpr hD
  · rw [Polynomial.polynomial_map_coe,Polynomial.polynomial_map_coe,← map_mul,eq]

def mapSemilinear (τ : F →+* F) : PowerSeries F →ₛₗ[τ] PowerSeries F where
  toFun := PowerSeries.map τ
  map_add' := map_add _
  map_smul' c f := by
    apply PowerSeries.ext
    intro n
    simp [PowerSeries.coeff_map,map_mul]

def mapClass (τ : F →+* F) : Classes F →ₛₗ[τ] Classes F :=
  (rational F).mapQ (rational F) (mapSemilinear τ) (fun _ h => mapRational τ h)

theorem mapClass_apply (τ : F →+* F) (f : PowerSeries F) :
    mapClass τ (cl f) = cl (PowerSeries.map τ f) := rfl

theorem mapClass_leftInverse (τ : F ≃+* F) :
    Function.LeftInverse (mapClass τ.symm.toRingHom) (mapClass τ.toRingHom) := by
  intro x
  obtain ⟨f,rfl⟩ := (rational F).mkQ_surjective x
  change mapClass τ.symm.toRingHom (mapClass τ.toRingHom (cl f)) = cl f
  rw [mapClass_apply,mapClass_apply]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map]; exact τ.symm_apply_apply _

theorem mapIndependent (τ : F ≃+* F) (f : I → PowerSeries F)
    (h : LinearIndependent F (fun i => cl (f i))) :
    LinearIndependent F (fun i => cl (PowerSeries.map τ.toRingHom (f i))) := by
  simpa only [Function.comp_def,LinearMap.toAddMonoidHom_coe,mapClass_apply] using
    h.map_of_surjective_injectiveₛ τ (mapClass τ.toRingHom).toAddMonoidHom τ.surjective
      (mapClass_leftInverse τ).injective (fun c m => (mapClass τ.toRingHom).map_smulₛₗ c m)

end
end I4Descenso.Rotation
