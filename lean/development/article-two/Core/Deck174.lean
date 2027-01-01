import Core.DeckRot174
noncomputable section
namespace II174.Deck
open IntermediateField Polynomial Module
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]
variable [IsAlgClosed Ω]

theorem fixedRotation (x y : Ω) (hx : Transcendental C x)
    [Algebra.IsAlgebraic C⟮x⟯ Ω] (φ : Ω ≃ₐ[C] Ω) {Q : ℕ}
    (hφ : φ x = x^Q) (hy : y ∈ IntermediateField.adjoin C {x,φ y})
    (ζ : C) (nz : ζ ≠ 0) (root : ζ^Q = 1) :
    IntermediateField.adjoin C {x,y} = IntermediateField.adjoin C {x,φ y} ∧
    ∃ τ : Ω ≃ₐ[C] Ω, τ x = algebraMap C Ω ζ * x ∧ τ (φ y) = φ y := by
  have sm (v : C⟮x⟯) : φ (v:Ω) ∈ C⟮x^Q⟯ := by
    refine maps φ ?_ v.property
    intro a ha
    rw [Set.mem_singleton_iff.mp ha,hφ]
    exact mem_adjoin_simple_self _ _
  have incl : C⟮x^Q⟯ ≤ C⟮x⟯ := by
    apply adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr (pow_mem (mem_adjoin_simple_self C x) Q)
  let α : C⟮x⟯ →+* C⟮x⟯ :=
    (φ.toRingEquiv.toRingHom.comp C⟮x⟯.val.toRingHom).codRestrict C⟮x⟯ fun z => incl (sm z)
  have st := stable φ.toRingEquiv α (fun _ => rfl) y ((pairMem x _ _).mp hy)
  refine ⟨?_,?_⟩
  · rw [pairEq,pairEq,st.1]
    rfl
  obtain ⟨ρ,hr⟩ := rotate x hx ζ nz
  have fix (v : C⟮x⟯) : ρ (φ (v:Ω)) = φ (v:Ω) := by
    refine fixes ρ ?_ (sm v)
    intro a ha
    rw [Set.mem_singleton_iff.mp ha,map_pow,hr,mul_pow,← map_pow,root,map_one,one_mul]
  have pc (i : ℕ) :
      ρ (algebraMap C⟮x⟯ Ω ((minpoly C⟮x⟯ (φ y)).coeff i)) =
      algebraMap C⟮x⟯ Ω ((minpoly C⟮x⟯ (φ y)).coeff i) := by
    have e : minpoly C⟮x⟯ (φ y) = (minpoly C⟮x⟯ y).map α := st.2
    rw [e,coeff_map]
    exact fix _
  obtain ⟨π,hπ⟩ := adjust ρ.toRingEquiv (φ y) pc
  let ψ := π.restrictScalars C
  have px : ψ x = x := π.commutes (⟨x,mem_adjoin_simple_self _ _⟩ : C⟮x⟯)
  exact ⟨ρ.trans ψ,by rw [AlgEquiv.trans_apply,hr,map_mul,ψ.commutes,px],hπ⟩

theorem deck (x y : Ω) (hx : Transcendental C x) [Algebra.IsAlgebraic C⟮x⟯ Ω]
    (σ : Ω ≃ₐ[C] Ω) {q : ℕ} (hσ : σ x = x^q)
    (hy : y ∈ IntermediateField.adjoin C {x, σ y}) (hq : 2 ≤ q)
    (n : ℕ) (ζ : C) (hζ : IsPrimitiveRoot ζ (q^n)) :
    ∃ τ : Ω ≃ₐ[C] Ω, τ x = algebraMap C Ω ζ * x ∧
      ∀ u ∈ IntermediateField.adjoin C {x,y}, ((τ^(q^n)) u = u ∧ τ u ∈ IntermediateField.adjoin C {x,y}) := by
  obtain ⟨eq,τ,tx,ty⟩ := fixedRotation x y hx (σ^n) (iterateX x σ hσ n)
    (iterateY x y σ hσ hy n) ζ (hζ.ne_zero (pow_ne_zero _ (by omega))) hζ.pow_eq_one
  refine ⟨τ,tx,?_⟩
  rw [eq]
  have px (m : ℕ) : (τ^m) x = algebraMap C Ω (ζ^m) * x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change τ ((τ^m) x) = _
      rw [ih,map_mul,τ.commutes,tx,← mul_assoc,← map_mul,pow_succ]
  have py (m : ℕ) : (τ^m) ((σ^n) y) = (σ^n) y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ']
      change τ ((τ^m) _) = _
      rw [ih,ty]
  intro u hu
  constructor
  · refine fixes _ ?_ hu
    intro v hv
    rcases Set.mem_insert_iff.mp hv with e|e
    · rw [e,px,hζ.pow_eq_one,map_one,one_mul]
    rw [Set.mem_singleton_iff.mp e,py]
  · refine maps τ ?_ hu
    intro v hv
    rcases Set.mem_insert_iff.mp hv with e|e
    · rw [e,tx]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin C _ (by simp))
    rw [Set.mem_singleton_iff.mp e,ty]
    exact subset_adjoin C _ (by simp)
end II174.Deck
