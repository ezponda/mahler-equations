import Core.Places183
noncomputable section
namespace II184
open II183 MvPolynomial
variable {K ι : Type} [Field K]

private theorem normalized (α : K) (U : ι → PowerSeries K) (Q : MvPolynomial ι (reg α)) :
    ∃ (R : MvPolynomial ι (Polynomial K)) (D : Polynomial K), D.eval α = 1 ∧
      MvPolynomial.map (Polynomial.evalRingHom α) R = MvPolynomial.map (sp α).toRingHom Q ∧
      eval₂Hom (algebraMap (Polynomial K) (PowerSeries K)) U R =
        D.toPowerSeries * eval₂Hom (germ α).toRingHom U Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨P,D,_,ne,h,s⟩ := a.property
    let c := Polynomial.C (D.eval α)⁻¹
    refine ⟨C (c*P),c*D,?_,?_,?_⟩
    · simp [c,ne]
    · rw [map_C,map_C]
      change C ((c*P).eval α) = C a.val.2
      rw [Polynomial.eval_mul,← s,← mul_assoc]
      simp [c,ne]
    · rw [eval₂Hom_C,eval₂Hom_C]
      change (c*P).toPowerSeries = (c*D).toPowerSeries * a.val.1
      rw [Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,h]
  | add p q ih jh =>
    obtain ⟨P,D,d,e,h⟩ := ih
    obtain ⟨Q,E,b,f,g⟩ := jh
    refine ⟨C E * P + C D * Q,D*E,by simp [d,b],?_,?_⟩
    · simp only [map_add,map_mul,map_C,e,f,Polynomial.coe_evalRingHom,d,b,map_one,one_mul]
    · simp only [map_add,map_mul,eval₂Hom_C,h,g,Polynomial.coe_mul]
      change E.toPowerSeries * _ + D.toPowerSeries * _ = _
      ring
  | mul_X p i ih =>
    obtain ⟨P,D,d,e,h⟩ := ih
    refine ⟨P*X i,D,d,?_,?_⟩
    · rw [map_mul,map_mul,e,map_X,map_X]
    · rw [map_mul,map_mul,h,eval₂Hom_X',eval₂Hom_X',mul_assoc]

theorem clear (α : K) (U : ι → PowerSeries K) (Q : MvPolynomial ι (reg α))
    (h : MvPolynomial.eval₂ (germ α).toRingHom U Q = 0) :
    ∃ R : MvPolynomial ι (Polynomial K),
      MvPolynomial.map (Polynomial.evalRingHom α) R = MvPolynomial.map (sp α).toRingHom Q ∧
      MvPolynomial.eval₂ (algebraMap (Polynomial K) (PowerSeries K)) U R = 0 := by
  obtain ⟨R,D,_,e,g⟩ := normalized α U Q
  change eval₂Hom (germ α).toRingHom U Q = 0 at h
  rw [h,mul_zero] at g
  exact ⟨R,e,g⟩
end II184
