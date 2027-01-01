import Core.Count168
import Core.Affine138
noncomputable section
namespace II168
open MvPolynomial
open scoped Classical
variable {Ω E J : Type} [Field Ω] [Field E]
    (ι : Ω →+* E) (σ : Ω ≃+* Ω) (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a))
    (L : J → MvPolynomial J Ω) (u : J → Ω)

def affine (ι : Ω →+* E) (L : J → MvPolynomial J Ω) (u : J → Ω) (x : J → E) :=
  fun i => ι (u i) + eval₂Hom ι x (L i)

def back (σ : Ω ≃+* Ω) (L : J → MvPolynomial J Ω) (u : J → Ω) :
    MvPolynomial J Ω →+* MvPolynomial J Ω :=
  (MvPolynomial.map σ.symm.toRingHom).comp (bind₁ (fun i => C (u i) + L i))

include comm in
theorem backEval (x : J → E) (P : MvPolynomial J Ω) :
    τ (eval₂Hom ι x (back σ L u P)) = eval₂Hom ι (affine ι L u (τ ∘ x)) P := by
  have H (Q : MvPolynomial J Ω) :
      τ (eval₂Hom ι x (MvPolynomial.map σ.symm.toRingHom Q)) =
        eval₂Hom ι (τ ∘ x) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [comm]
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,map_X,eval₂Hom_X',Function.comp_apply]
  unfold back
  rw [RingHom.comp_apply,H]
  change eval₂Hom ι (τ ∘ x) (bind₁ (fun i => C (u i) + L i) P) = _
  rw [eval₂Hom_bind₁]
  simp only [map_add,eval₂Hom_C]
  rfl

def action (σ : Ω ≃+* Ω) (L : J → MvPolynomial J Ω) (add : ∀ i, II132.additive (L i)) :
    (J → Ω) →+ (J → Ω) :=
  AddMonoidHom.mk' (fun k i => eval (σ ∘ k) (L i)) (by
    intro x y
    funext i
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y by ext; simp,add i]
    rfl)

theorem shiftedEval [Infinite Ω] (x : J → E) (k : J → Ω)
    (P : MvPolynomial J Ω) (h : II132.additive P) :
    eval₂Hom ι (x + ι ∘ k) P = eval₂Hom ι x P + ι (eval k P) := by
  have H : bind₁ (fun i => X i + C (k i)) P = P + C (eval k P) := by
    apply MvPolynomial.funext
    intro y
    change eval₂Hom (RingHom.id Ω) y (bind₁ _ P) = _
    rw [eval₂Hom_bind₁,map_add,eval_C]
    change eval (fun i => eval y (X i + C (k i))) P = _
    simp only [map_add,eval_X,eval_C]
    exact h y k
  have A := congrArg (eval₂Hom ι x) H
  rw [eval₂Hom_bind₁,map_add,eval₂Hom_C] at A
  simp only [map_add,eval₂Hom_X',eval₂Hom_C] at A
  exact A

include comm in
theorem moved [Infinite Ω] (x : J → E) (sol : affine ι L u (τ ∘ x) = x)
    (add : ∀ i, II132.additive (L i)) (k : J → Ω) (P : MvPolynomial J Ω) :
    eval₂Hom ι (x + ι ∘ k) (back σ L u P) =
      τ.symm (eval₂Hom ι (x + ι ∘ action σ L add k) P) := by
  apply τ.injective
  rw [backEval ι σ τ comm,RingEquiv.apply_symm_apply]
  have E : τ ∘ (x + ι ∘ k) = τ ∘ x + ι ∘ (σ ∘ k) := by ext; simp [comm]
  rw [E]
  congr 2
  funext i
  rw [affine,shiftedEval ι _ _ _ (add i),← add_assoc]
  exact congrArg (fun z => z + ι (eval (σ ∘ k) (L i))) (congrFun sol i)

include comm in
theorem forward (x : J → E) (sol : affine ι L u (τ ∘ x) = x)
    (P : MvPolynomial J Ω) (ker : ∀ Q, eval₂Hom ι x Q = 0 ↔ P ∣ Q)
    (y : J → Ω) (hy : eval y P = 0) :
    eval (u + fun i => eval (σ ∘ y) (L i)) P = 0 := by
  have H : P ∣ back σ L u P := by
    rw [← ker]
    apply τ.injective
    rw [backEval ι σ τ comm,sol,map_zero,ker]
  obtain ⟨B,hB⟩ := H
  have D := backEval (RingHom.id Ω) σ σ (fun _ => rfl) L u y P
  rw [hB,map_mul,show eval₂Hom (RingHom.id Ω) y P = 0 from hy,zero_mul,map_zero] at D
  exact D.symm
end II168
