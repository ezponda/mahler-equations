import Core.Relation168
noncomputable section
namespace II168
open MvPolynomial

variable {Ω E I : Type} [Field Ω] [Field E] [IsAlgClosed Ω]
    {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]
    (ι : Ω →+* E) (σ : Ω ≃+* Ω) (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a))
    (L : Option I → MvPolynomial (Option I) Ω) (u : Option I → Ω)
    (a b : Ω)

variable [Fintype I] [LinearOrder (Option I)]
set_option maxHeartbeats 350000 in
include comm in
theorem depend (x : Option I → E) (sol : affine ι L u (τ ∘ x) = x)
    (inj : Function.Injective (eval₂Hom ι (x ∘ some))) (add : ∀ i, II132.additive (L i))
    (law : LastLaw L a b l) (ha : a ≠ 0) (hb : b ≠ 0)
    (den : ∀ P : MvPolynomial I Ω,
      (∀ n, ∀ k ∈ level (action σ L add) n, eval (k ∘ some) P = 0) → P = 0)
    (cap : ∀ i j, (II129.axis (L i) j).natDegree ≤ l)
    (lo : ∀ i j, i < j → (II129.axis (L i) j).coeff 1 = 0)
    (diag : ∀ i, (II129.axis (L i) i).coeff 1 ≠ 0)
    (dep : ∃ P, P ≠ 0 ∧ eval₂Hom ι x P = 0) :
    Relation l ι σ x (fun y i => eval y (L i)) := by
  let D := addMotion ι x
  let e := optionEquivLeft Ω I
  have E (Q) : D.ev (e Q) = eval₂Hom ι x Q := by
    change eval₂Hom ι x (e.symm (e Q)) = _
    rw [AlgEquiv.symm_apply_apply]
  have bad := badMotion ι x dep
  have H := injMotion ι x inj
  obtain ⟨P,pr,_,ker⟩ := equation D.ev H bad
  have irr : Irreducible (e.symm P) := (MulEquiv.irreducible_iff e.symm).mpr pr.irreducible
  have eq (p) : eval₂Hom ι x p = 0 ↔ e.symm P ∣ p := by
    rw [← E,ker,← map_dvd_iff e.toRingEquiv]
    change P ∣ e p ↔ e (e.symm P) ∣ e p
    rw [e.apply_symm_apply]
  have dense := D.projected (action σ L add) H bad
    (pullLast ι σ τ comm L u a b x sol inj add law hp.out.one_lt hb)
    (dropNone I Ω) den _ (pickNone I Ω) (fun k => k.property)
    σ a b ha hb (liftLast σ L a b add law) ι (fiberMotion ι x)
  exact addRel l ι (e.symm P) irr x eq D.stab dense (onStab ι x) σ L add u
    (forward ι σ τ comm L u x sol (e.symm P) eq) cap lo diag
end II168
