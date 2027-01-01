import Core.Skew168
import Core.Translate168
import Core.Pull168
noncomputable section
namespace II168
open MvPolynomial
open scoped Classical
variable {Ω E I : Type} [Field Ω] [Field E] [Infinite Ω]
    (ι : Ω →+* E) (σ : Ω ≃+* Ω) (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a))
    (L : Option I → MvPolynomial (Option I) Ω) (u : Option I → Ω)

def cut : MvPolynomial (Option I) Ω →+* MvPolynomial I Ω :=
  (bind₁ (fun i : Option I => i.elim 0 X)).toRingHom

omit [Infinite Ω] in
theorem cutEval (x : Option I → Ω) (P : MvPolynomial (Option I) Ω) :
    eval (x ∘ some) (cut P) = eval (x - Pi.single none (x none)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [cut]
  | add p q h k => rw [map_add,map_add,h,k,map_add]
  | mul_X p i h =>
    rw [map_mul,map_mul,h,map_mul]
    cases i <;> simp [cut]

variable {l : ℕ} (a b : Ω)
def LastLaw (L : Option I → MvPolynomial (Option I) Ω) (a b : Ω) (l : ℕ) :=
  ∀ y, (fun i => eval (Pi.single none y) (L i)) =
    Pi.single none (a*y + b*y^l)

omit [Infinite Ω] in
theorem decompose (add : ∀ i, II132.additive (L i))
    (law : LastLaw L a b l) (x : Option I → Ω) (i : Option I) :
    eval x (back σ L u (X i)) =
      eval (x ∘ some) (cut (back σ L u (X i))) +
        (Pi.single none (σ.symm a * x none + σ.symm b * x none ^ l) : Option I → Ω) i := by
  let y := x - Pi.single none (x none)
  rw [cutEval]
  apply σ.injective
  have E (z) : σ (eval z (back σ L u (X i))) =
      u i + eval (σ ∘ z) (L i) := by
    change σ (eval₂Hom (RingHom.id Ω) z _) = _
    rw [backEval (RingHom.id Ω) σ σ (fun _ => rfl),eval₂Hom_X']
    rfl
  rw [map_add,E,E]
  have e : σ ∘ x = σ ∘ y + Pi.single none (σ (x none)) := by
    funext j
    cases j <;> simp [y]
  rw [e,add i,← add_assoc,congrFun (law (σ (x none))) i]
  cases i <;> simp [y]

abbrev split (I Ω : Type) [Field Ω] := optionEquivLeft Ω I

def prior := cut.comp ((back σ L u).comp (rename some).toRingHom)

theorem prior_eq (add : ∀ i, II132.additive (L i)) (law : LastLaw L a b l)
    (p : MvPolynomial I Ω) :
    (split I Ω).symm (Polynomial.C (prior σ L u p)) =
    back σ L u ((split I Ω).symm (Polynomial.C p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [prior,split,optionEquivLeft_symm_C_C,back,cut]
  | add p q h k => rw [map_add,map_add,map_add,h,k,map_add,map_add,map_add]
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h,map_mul,map_mul,map_mul]
    congr 1
    unfold split
    rw [optionEquivLeft_symm_C_X]
    apply MvPolynomial.funext
    intro x
    have H := evalAt_C (RingHom.id Ω) x (prior σ L u (X i))
    change eval x ((optionEquivLeft Ω I).symm (Polynomial.C _)) = _
    refine H.trans ?_
    have d := decompose σ L u a b add law x (some i)
    simp only [Pi.single_eq_of_ne (Option.some_ne_none i),add_zero] at d
    change eval (x ∘ some) (cut (back σ L u (rename some (X i)))) = _
    rw [rename_X]
    exact d.symm

def lastPoly (l : ℕ) :=
  Polynomial.C (cut (back σ L u (X none))) +
    (Polynomial.C (C (σ.symm a)) * Polynomial.X +
      Polynomial.C (C (σ.symm b)) * Polynomial.X ^ l)

theorem last_eq (add : ∀ i, II132.additive (L i)) (law : LastLaw L a b l) :
    (split I Ω).symm (lastPoly σ L u a b l) =
    back σ L u ((split I Ω).symm Polynomial.X) := by
  unfold split
  rw [optionEquivLeft_symm_X]
  apply MvPolynomial.funext
  intro x
  have E := decompose σ L u a b add law x none
  rw [E,Pi.single_eq_same]
  change evalAt (RingHom.id Ω) x (lastPoly σ L u a b l) = _
  unfold lastPoly
  rw [map_add,map_add,map_mul,map_mul,map_pow,evalAt_X,evalAt_C,evalAt_C,evalAt_C,
    eval₂Hom_C,eval₂Hom_C]
  rfl

omit [Infinite Ω] in
theorem last_degree (hl : 1 < l) (hb : b ≠ 0) :
    (lastPoly σ L u a b l).natDegree = l := by
  unfold lastPoly
  rw [← add_assoc,Polynomial.natDegree_add_eq_right_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X_pow _ _ (by simp [hb])
  rw [Polynomial.natDegree_C_mul_X_pow _ _ (by simp [hb])]
  apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (lt_of_le_of_lt _ hl)
  exact max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))

include comm in
theorem pullLast [IsAlgClosed Ω] (x : Option I → E) (sol : affine ι L u (τ ∘ x) = x)
    (inj : Function.Injective (eval₂Hom ι (x ∘ some))) (add : ∀ i, II132.additive (L i))
    (law : LastLaw L a b l) (hl : 1 < l) (hb : b ≠ 0) :
    (addMotion ι x).Pull (action σ L add) l := by
  let D := addMotion ι x
  let F := action σ L add
  let A := prior σ L u
  let Y := lastPoly σ L u a b l
  have H (k) (p q : Polynomial (MvPolynomial I Ω))
      (h : (split I Ω).symm q = back σ L u ((split I Ω).symm p)) :
      D.ev (D.T k q) = τ.symm (D.ev (D.T (F k) p)) := by
    unfold D
    rw [evalMotion,evalMotion]
    change eval₂Hom ι _ ((split I Ω).symm q) = τ.symm (eval₂Hom ι _ ((split I Ω).symm p))
    rw [h]
    exact moved ι σ τ comm L u x sol add k _
  have B (k c) := H k _ _ (prior_eq σ L u a b add law c)
  apply D.pull F A Y τ.symm B (fun k => H k _ _ (last_eq σ L u a b add law)) _
    (last_degree σ L u a b hl hb)
  apply D.pull_inj A τ.symm (injMotion ι x inj)
  intro c
  have E := B 0 c
  rw [map_zero,D.apply_zero,D.apply_zero] at E
  exact E
end II168
