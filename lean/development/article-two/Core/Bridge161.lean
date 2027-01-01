import Core.Main159
noncomputable section
namespace II161
open II150 II159 MvPolynomial
attribute [local instance] II118.psZero
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {s : Columns l j G} {i : Fin s.count}
    {C : Type} [Field C] [Algebra (ZMod l) C]

private theorem compat {m : ℕ} (P : TestPoly C m)
    (y : Fin m → MvPolynomial (Fin m) (II155.E C)) :
    eval₂Hom (MvPolynomial.C.comp (II155.rf C)) y (II105.rationalize P) =
    eval₂Hom (MvPolynomial.C.comp (II155.ps C)) y (toPoly C m P) := by
  have x := II155.inc_X C
  have c := II155.inc_C C
  rw [II155.inc_base] at x
  simp only [II155.inc_base] at c
  induction P using MvPolynomial.induction_on with
  | C a => simp [II105.rationalize,toPoly,c]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k ih =>
    rw [map_mul,map_mul,ih,map_mul,map_mul]
    cases k <;> simp [II105.rationalize,toPoly,x]

theorem bridge (r : Row l j s i) (n : ℕ) (D : Polynomial C) (P : TestPoly C s.dim)
    (hD : D.coeff 0 ≠ 0) (h : Presents C r n D P)
    (y : Fin s.dim → MvPolynomial (Fin s.dim) (II155.E C)) :
    eval₂Hom (MvPolynomial.C.comp (II155.rf C)) y
      (MvPolynomial.C ((algebraMap (Polynomial C) (RatFunc C) D)⁻¹) * II105.rationalize P) =
      (r.run ((WittVector.map (MvPolynomial.C.comp (II155.ps C))).comp (redLift l j C)) y).coeff n := by
  have hd : D ≠ 0 := by intro e; simp [e] at hD
  have hn := (map_ne_zero_iff (algebraMap (Polynomial C) (RatFunc C))
    (IsFractionRing.injective _ _)).mpr hd
  have he := II155.inc_poly C D
  rw [II155.inc_base] at he
  unfold Presents at h
  rw [map_mul,compat,h,map_mul,eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,
    ← he,← mul_assoc,← map_mul,← map_mul,inv_mul_cancel₀ hn,map_one,map_one,one_mul]
  have e : WittVector.map (eval₂Hom (MvPolynomial.C.comp (II155.ps C)) y)
      (WittVector.map (MvPolynomial.map (PowerSeries.map (redCoeffs l j C))) r.univ) =
      r.run ((WittVector.map (MvPolynomial.C.comp (II155.ps C))).comp (redLift l j C)) y := by
    rw [Row.univ,natural,natural]
    congr 1
    · apply RingHom.ext
      intro x
      ext k
      simp only [RingHom.comp_apply,WittVector.map_coeff,universal,MvPolynomial.map_C,
        eval₂Hom_C,redLift,redCoeffs]
    · funext k
      simp
  rw [← e]; simp only [WittVector.map_coeff]
end II161
