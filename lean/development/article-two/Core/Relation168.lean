import Core.Leading168
import Core.AddRel168
noncomputable section
namespace II168
open MvPolynomial
open scoped Classical
variable {Ω E I : Type} [Field Ω] [Field E] [IsAlgClosed Ω]
    {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]
    (ι : Ω →+* E) (σ : Ω ≃+* Ω) (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a))
    (L : Option I → MvPolynomial (Option I) Ω) (u : Option I → Ω)
    (a b : Ω)

omit hp [IsAlgClosed Ω] [CharP Ω l] in
theorem liftLast (add : ∀ i, II132.additive (L i)) (law : LastLaw L a b l)
    (x : (dropNone I Ω).ker) (y : Ω) (eq : a * σ y + b * σ y ^ l = pickNone I Ω x) :
    ∃ z : (dropNone I Ω).ker, pickNone I Ω z = y ∧ action σ L add z.val = x.val := by
  refine ⟨⟨Pi.single none y,?_⟩,by simp [pickNone],?_⟩
  · ext i
    change (Pi.single none y : Option I → Ω) (some i) = 0
    simp
  change (fun i => eval (σ ∘ (Pi.single none y : Option I → Ω)) (L i)) = _
  rw [show σ ∘ (Pi.single none y : Option I → Ω) = Pi.single none (σ y) by
        ext j; cases j <;> simp,law,eq]
  ext i
  cases i with
  | none => exact Pi.single_eq_same _ _
  | some i =>
    have H := congrFun (show x.val ∘ some = 0 from x.property) i
    simp only [Function.comp_apply,Pi.zero_apply] at H
    simp [H]

variable {J : Type} [Fintype J]
def Relation (l : ℕ) (ι : Ω →+* E) (σ : Ω ≃+* Ω) (x : J → E) (f : (J → Ω) → J → Ω) :=
  ∃ R : J → Polynomial Ω,
      (∀ i x y, (R i).eval (x+y) = (R i).eval x + (R i).eval y) ∧
      (∃ i, (R i).coeff 1 ≠ 0) ∧ (∃ b : Ω, ∑ i, (R i).eval₂ ι (x i) = ι b) ∧
      ∃ a b : Ω, a ≠ 0 ∧ ∀ y, ∑ i, (R i).eval (f y i) =
        a * (∑ i, ((R i).map σ.toRingHom).eval (y i)) +
        b * (∑ i, ((R i).map σ.toRingHom).eval (y i))^l


theorem badMotion (x : Option I → E) (dep : ∃ P, P ≠ 0 ∧ eval₂Hom ι x P = 0) :
    ∃ P, P ≠ 0 ∧ (addMotion ι x).ev P = 0 := by
  obtain ⟨Q,hQ,z⟩ := dep
  let e := optionEquivLeft Ω I
  exact ⟨e Q,(map_ne_zero_iff _ e.injective).mpr hQ,by
    change eval₂Hom ι x (e.symm (e Q)) = _
    rw [AlgEquiv.symm_apply_apply,z]⟩

theorem onStab (x : Option I → E) (k) (hk : k ∈ (addMotion ι x).stab) (p) :
    eval₂Hom ι (x + ι ∘ k) p = 0 ↔ eval₂Hom ι x p = 0 := by
  let e := optionEquivLeft Ω I
  have d := hk (e p)
  rw [evalMotion] at d
  change eval₂Hom ι _ (e.symm (e p)) = 0 ↔ eval₂Hom ι x (e.symm (e p)) = 0 at d
  rwa [AlgEquiv.symm_apply_apply] at d
end II168
