import Core.Count168
namespace II168.Motion
open Polynomial
variable {R G E : Type} [CommRing R] [AddCommGroup G] [Field E]
    (D : Motion G R E) (F : G →+ G) (α : R →+* R) (Y : Polynomial R) (τ : E ≃+* E)

theorem pull_inj (inj : Function.Injective (D.ev.comp Polynomial.C))
    (h : ∀ c, D.ev (Polynomial.C (α c)) = τ (D.ev (Polynomial.C c))) :
    Function.Injective α := by
  intro c d e
  apply inj
  apply τ.injective
  simp only [RingHom.comp_apply,← h,e]

theorem pull_eval (hc : ∀ k c, D.ev (D.T k (C (α c))) = τ (D.ev (D.T (F k) (C c))))
    (hx : ∀ k, D.ev (D.T k Y) = τ (D.ev (D.T (F k) X)))
    (P : Polynomial R) (k : G) :
    D.ev (D.T k ((P.map α).comp Y)) = τ (D.ev (D.T (F k) P)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,add_comp,map_add,hp,hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      mul_comp,pow_comp,C_comp,X_comp,map_mul,map_pow,hc,hx]

theorem pull [IsDomain R] {l : ℕ}
    (hc : ∀ k c, D.ev (D.T k (C (α c))) = τ (D.ev (D.T (F k) (C c))))
    (hx : ∀ k, D.ev (D.T k Y) = τ (D.ev (D.T (F k) X)))
    (inj : Function.Injective α) (deg : Y.natDegree = l) : D.Pull F l := by
  intro P _
  refine ⟨(P.map α).comp Y,?_,?_⟩
  · rw [natDegree_comp,natDegree_map_eq_of_injective inj,deg,mul_comm]
  intro k hk
  rw [D.pull_eval F α Y τ hc hx,hk,map_zero]
end II168.Motion
