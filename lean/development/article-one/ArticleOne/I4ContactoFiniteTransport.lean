import ArticleOne.I4ContactoFiniteNorm
import ArticleOne.I4ContactoAffineRank
open ArticleI NumberField MvPolynomial Real
namespace I4Contacto
noncomputable section

theorem rankAndIdeal_map {F G I : Type} [NormedField F] [NormedField G] [Fintype I]
    (e : F ≃+* G) (φ : K →+* F) (y : I → F) {f : I → Series} {α : K}
    (h : I4Descenso.Specialization.RankAndIdeal φ f α y) :
    I4Descenso.Specialization.RankAndIdeal (e.toRingHom.comp φ) f α (e ∘ y) := by
  let ψ := e.toRingHom.comp φ
  let : Algebra K F := φ.toAlgebra
  let : Algebra K G := ψ.toAlgebra
  let ea : F ≃ₐ[K] G := {toRingEquiv := e, commutes' := fun _ => rfl}
  have fe := (IntermediateField.adjoin K (Set.range y)).equivMap ea.toAlgHom
  rw [IntermediateField.adjoin_map,← Set.range_comp] at fe
  change _ ∧ RingHom.ker (aeval (e ∘ y) : MvPolynomial I K →ₐ[K] G).toRingHom = _
  constructor
  · exact fe.trdeg_eq.symm.trans h.1
  · rw [← h.2]
    ext P
    simp only [RingHom.mem_ker]
    change eval₂Hom (e.toRingHom.comp φ) (fun i => e.toRingHom (y i)) P = 0 ↔ eval₂Hom φ y P = 0
    rw [← MvPolynomial.map_eval₂Hom φ y e.toRingHom]
    exact map_eq_zero_iff e.toRingHom e.injective

variable {E : Type} [Field E] [NumberField E]

theorem finitePowerValues {I : Type} [Fintype I] (v : FinitePlace E)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) (α : K) (f : I → Series) (i : I) :
    WithAbs.equiv (finitePowerAbs v) (values51 (finitePowerEmbedding v φ) α f i) =
      values51 φ α f i := by
  let e := WithAbs.equiv (finitePowerAbs v)
  let u : WithAbs (finitePowerAbs v) ≃ᵤ I4Descenso.evaluationField (.inr v) :=
    normPowerUniformEquiv ((Module.finrank ℚ E : ℝ)⁻¹) (inv_pos.mpr finitePowerPos) (finiteEvaluationUltra v)
  change e (∑' n, placeTerm (finitePowerEmbedding v φ) (finitePowerEmbedding v φ α) (f i) n) =
    ∑' n, placeTerm φ (φ α) (f i) n
  rw [Function.LeftInverse.map_tsum (g:=e) _ u.continuous u.continuous_symm e.symm_apply_apply]
  congr 1

theorem finitePowerRankAndIdeal {I : Type} [Fintype I] (v : FinitePlace E)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) (α : K) (f : I → Series)
    (h : I4Descenso.Specialization.RankAndIdeal (finitePowerEmbedding v φ)
      f α (values51 (finitePowerEmbedding v φ) α f)) :
    I4Descenso.Specialization.RankAndIdeal φ f α (values51 φ α f) := by
  let e := WithAbs.equiv (finitePowerAbs v)
  have he : e.toRingHom.comp (finitePowerEmbedding v φ) = φ := by
    ext x
    exact e.apply_symm_apply (φ x)
  have hy : e ∘ values51 (finitePowerEmbedding v φ) α f = values51 φ α f :=
    funext (finitePowerValues v φ α f)
  simpa only [he,hy] using rankAndIdeal_map e _ _ h

theorem finitePowerEval {I : Type} [Fintype I] (v : FinitePlace E)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) (α : K) (f : I → Series)
    (P : MvPolynomial I ℤ) :
    WithAbs.equiv (finitePowerAbs v)
        (eval₂Hom (Int.castRingHom _) (values51 (finitePowerEmbedding v φ) α f) P) =
      eval₂Hom (Int.castRingHom _) (values51 φ α f) P := by
  let e := WithAbs.equiv (finitePowerAbs v)
  change e.toRingHom (eval₂Hom (Int.castRingHom _) (values51 (finitePowerEmbedding v φ) α f) P) = _
  have wf : (fun i => e.toRingHom (values51 (finitePowerEmbedding v φ) α f i)) =
      values51 φ α f := funext (finitePowerValues v φ α f)
  have hc : e.toRingHom.comp (Int.castRingHom _) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [MvPolynomial.map_eval₂Hom,hc,wf]

theorem finitePowerExpBound (v : FinitePlace E) (x : WithAbs (finitePowerAbs v)) (D : ℝ)
    (h : exp (-D) ≤ ‖x‖) :
    exp (-(Module.finrank ℚ E : ℝ)*D) ≤ ‖WithAbs.equiv (finitePowerAbs v) x‖ := by
  let N : ℝ := Module.finrank ℚ E
  have p : 0 < N := finitePowerPos
  change exp (-D) ≤ ‖WithAbs.equiv (finitePowerAbs v) x‖^N⁻¹ at h
  have t := rpow_le_rpow (exp_pos _).le h p.le
  rw [← exp_mul,rpow_inv_rpow (norm_nonneg _) p.ne'] at t
  rw [show -D * N = -(N*D) by ring] at t
  simpa only [neg_mul] using t
