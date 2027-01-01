import Core.DeckBase174
noncomputable section
namespace II174.Deck
open IntermediateField Polynomial Module
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]
variable [IsAlgClosed Ω]

private theorem interchange (x z : Ω) (hx : Transcendental C x) (hz : Transcendental C z)
    [Algebra.IsAlgebraic C⟮x⟯ Ω] (eq : C⟮z⟯ = C⟮x⟯) :
    ∃ ρ : Ω ≃ₐ[C] Ω, ρ x = z := by
  let : IsAlgClosure C⟮x⟯ Ω := ⟨inferInstance,inferInstance⟩
  have em : ∃ b : RatFunc C ≃ₐ[C] C⟮x⟯, (b RatFunc.X : Ω) = z := by
    rw [← eq]
    exact ⟨RatFunc.algEquivOfTranscendental z hz,RatFunc.algEquivOfTranscendental_X z hz⟩
  obtain ⟨b,hb⟩ := em
  let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans b
  let r := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have comm (a : C⟮x⟯) : r (a : Ω) = (e a : Ω) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv a
  let ρ : Ω ≃ₐ[C] Ω := { r with
    commutes' := fun a => (comm (algebraMap C C⟮x⟯ a)).trans
      (congrArg (fun u : C⟮x⟯ => (u:Ω)) (e.commutes a)) }
  refine ⟨ρ,?_⟩
  change r x = z
  have H := comm (RatFunc.algEquivOfTranscendental x hx RatFunc.X)
  simpa only [e,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,
    RatFunc.algEquivOfTranscendental_X,hb] using H

theorem rotate (x : Ω) (hx : Transcendental C x) [Algebra.IsAlgebraic C⟮x⟯ Ω]
    (ζ : C) (nz : ζ ≠ 0) : ∃ ρ : Ω ≃ₐ[C] Ω, ρ x = algebraMap C Ω ζ * x := by
  let z := algebraMap C Ω ζ * x
  have hz : Transcendental C z := by
    intro h
    apply hx
    have e : algebraMap C Ω ζ⁻¹ * z = x := by
      unfold z
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nz,map_one,one_mul]
    exact e ▸ ((isIntegral_algebraMap (R:=C) (A:=Ω) (x:=ζ⁻¹)).mul h.isIntegral).isAlgebraic
  have eq : C⟮z⟯ = C⟮x⟯ := by
    unfold z
    rw [mul_comm,adjoin_simple_mul_algebraMap x ζ nz]
  exact interchange x z hx hz eq

theorem adjust {K : Type} [Field K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (ρ : Ω ≃+* Ω) (y : Ω)
    (fix : ∀ i, ρ (algebraMap K Ω ((minpoly K y).coeff i)) =
      algebraMap K Ω ((minpoly K y).coeff i)) :
    ∃ π : Ω ≃ₐ[K] Ω, π (ρ y) = y := by
  let : IsAlgClosure K Ω := ⟨inferInstance,inferInstance⟩
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic y)
  have he : (minpoly K y).map (ρ.toRingHom.comp (algebraMap K Ω)) =
      (minpoly K y).map (algebraMap K Ω) := by
    ext i
    rw [coeff_map,coeff_map]; exact fix _
  have E := congrArg ρ.toRingHom (minpoly.aeval K y)
  rw [aeval_def,hom_eval₂,map_zero,← eval_map,he,eval_map] at E
  exact E
end II174.Deck
