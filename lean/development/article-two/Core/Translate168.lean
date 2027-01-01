import Core.Count168
import Core.Coset136

noncomputable section
namespace II168
open MvPolynomial
variable {I Ω E : Type} [Field Ω] [Field E] (ι : Ω →+* E) (x : Option I → E)

def evalAt := (MvPolynomial.eval₂Hom ι x).comp (optionEquivLeft Ω I).symm.toRingEquiv.toRingHom

theorem evalAt_C (c : MvPolynomial I Ω) :
    evalAt ι x (Polynomial.C c) = eval₂Hom ι (x ∘ some) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [evalAt,optionEquivLeft_symm_C_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    simp [evalAt,optionEquivLeft_symm_C_X]

theorem evalAt_X : evalAt ι x Polynomial.X = x none := by simp [evalAt,optionEquivLeft_symm_X]

variable [IsAlgClosed Ω]

def move (k : Option I → Ω) : Polynomial (MvPolynomial I Ω) ≃+* Polynomial (MvPolynomial I Ω) :=
  ((optionEquivLeft Ω I).symm.toRingEquiv.trans (II136.translate k)).trans
    (optionEquivLeft Ω I).toRingEquiv

theorem move_C (k : Option I → Ω) (c : MvPolynomial I Ω) :
    move k (Polynomial.C c) = Polynomial.C (II127.tr (k ∘ some) c) := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    change optionEquivLeft Ω I (II127.tr k ((optionEquivLeft Ω I).symm _)) = _
    simp [optionEquivLeft_symm_C_C,II127.tr]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul]
    apply congrArg (fun z => Polynomial.C (II127.tr (k ∘ some) p) * z)
    change optionEquivLeft Ω I (II127.tr k ((optionEquivLeft Ω I).symm (Polynomial.C (X i)))) = _
    simp [optionEquivLeft_symm_C_X,II127.tr]

theorem move_X (k : Option I → Ω) :
    move k Polynomial.X = Polynomial.X + Polynomial.C (C (k none)) := by
  change optionEquivLeft Ω I (II127.tr k ((optionEquivLeft Ω I).symm Polynomial.X)) = _
  simp [optionEquivLeft_symm_X,II127.tr]

theorem move_formula (k : Option I → Ω) (P : Polynomial (MvPolynomial I Ω)) :
    move k P = (P.map (II136.translate (k ∘ some)).toRingHom).comp
      (Polynomial.X + Polynomial.C (C (k none))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,Polynomial.map_add,Polynomial.add_comp]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,move_C,move_X]
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
      Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
    rfl

theorem symm_move (k : Option I → Ω) (P : Polynomial (MvPolynomial I Ω)) :
    (optionEquivLeft Ω I).symm (move k P) = II127.tr k ((optionEquivLeft Ω I).symm P) :=
  (optionEquivLeft Ω I).symm_apply_apply _

def addMotion : Motion (Option I → Ω) (MvPolynomial I Ω) E where
  ev := evalAt ι x
  T := move
  apply_zero := by
    intro P
    apply (optionEquivLeft Ω I).symm.injective
    simp only [symm_move]
    apply MvPolynomial.funext
    intro z
    rw [II127.evalTr,add_zero]
  add := by
    intro k b P
    apply (optionEquivLeft Ω I).symm.injective
    simp only [symm_move]
    apply MvPolynomial.funext
    intro z
    rw [II127.evalTr,II127.evalTr,II127.evalTr,add_assoc]
  deg := by
    intro k P
    rw [move_formula,II126.translation]

theorem evalMotion (k : Option I → Ω) (P : Polynomial (MvPolynomial I Ω)) :
    (addMotion ι x).ev ((addMotion ι x).T k P) = evalAt ι (x + ι ∘ k) P := by
  change eval₂Hom ι x ((optionEquivLeft Ω I).symm (move k P)) =
    eval₂Hom ι (x + ι ∘ k) ((optionEquivLeft Ω I).symm P)
  rw [symm_move,II127.tr,aeval_eq_bind₁,eval₂Hom_bind₁]
  congr 2
  funext i
  simp

theorem injMotion (h : Function.Injective (eval₂Hom ι (x ∘ some))) :
    Function.Injective ((addMotion ι x).ev.comp Polynomial.C) := by
  intro p q eq
  apply h
  rw [← evalAt_C,← evalAt_C]
  exact eq

def dropNone (I Ω : Type) [Field Ω] : (Option I → Ω) →+ (I → Ω) :=
  AddMonoidHom.mk' (fun k => k ∘ some) (fun _ _ => rfl)

def pickNone (I Ω : Type) [Field Ω] : (dropNone I Ω).ker →+ Ω :=
  AddMonoidHom.mk' (fun k => k.val none) (fun _ _ => rfl)

theorem fiberMotion (k : (dropNone I Ω).ker) (P : Polynomial (MvPolynomial I Ω)) :
    (addMotion ι x).ev ((addMotion ι x).T k.val P) =
      (P.map ((addMotion ι x).ev.comp Polynomial.C)).eval
        ((addMotion ι x).ev Polynomial.X + ι (pickNone I Ω k)) := by
  have E : (x + ι ∘ k.val) ∘ some = x ∘ some := by
    funext j
    have eq : k.val (some j) = 0 := congrFun (show k.val ∘ some = 0 from k.property) j
    simp [eq]
  rw [evalMotion]
  change _ = (P.map ((evalAt ι x).comp Polynomial.C)).eval (evalAt ι x Polynomial.X + ι (k.val none))
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,Polynomial.map_add,Polynomial.eval_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,evalAt_C,E,evalAt_X,evalAt_X]
    simp [evalAt_C]

end II168
