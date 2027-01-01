import Core.Add142
noncomputable section
namespace II143
open Polynomial II131 II142
variable {K : Type} [Field K] {P Q L J A B T U V : K[X]}
def tw (σ : K ≃+* K) (P : K[X]) := P.map σ.toRingHom
theorem comp (σ : K ≃+* K) (P Q : K[X]) :
    tw σ (P.comp Q) = (tw σ P).comp (tw σ Q) := map_comp ..
theorem inv (σ : K ≃+* K) (P : K[X]) : tw σ.symm (tw σ P) = P := by
  ext i
  simp [tw,coeff_map]
theorem add (σ : K ≃+* K) (a : AdditiveEval P) : AdditiveEval (tw σ P) := by
  intro x y
  obtain ⟨x,rfl⟩ := σ.surjective x
  obtain ⟨y,rfl⟩ := σ.surjective y
  rw [← map_add]
  have e (z : K) : (tw σ P).eval (σ z) = σ (P.eval z) := eval_map_apply (p := P) σ.toRingHom z
  rw [e,e,e,a,map_add]
theorem factor (σ : K ≃+* K) (c : Common P Q U V)
    (a : AdditiveEval A) (b : AdditiveEval B)
    (h : A.comp (tw σ P) = B.comp (tw σ Q)) :
    ∃ T : K[X], AdditiveEval T ∧ A = T.comp (tw σ U) ∧ B = T.comp (tw σ V) := by
  have e := congrArg (tw σ.symm) h
  rw [comp,comp,inv,inv] at e
  obtain ⟨R,r,u,v⟩ := c.universal _ _ (add _ a) (add _ b) e
  refine ⟨tw σ R,add _ r,?_,?_⟩
  · rw [← comp,← u]; exact (inv σ.symm A).symm
  · rw [← comp,← v]; exact (inv σ.symm B).symm
structure Pair (σ : K ≃+* K) (L J P Q : K[X]) : Prop where
  target : AdditiveEval J
  left : AdditiveEval P
  right : AdditiveEval Q
  lp : P.coeff 1 ≠ 0
  lq : Q.coeff 1 ≠ 0
  e : P.comp L = J.comp (tw σ P)
  f : Q.comp L = J.comp (tw σ Q)
variable {σ : K ≃+* K}
theorem join (x : Pair σ L J P Q) (y : Pair σ L T A B)
    (c : Common Q A U V) :
    ∃ W, Pair σ L W (U.comp P) (V.comp B) := by
  have h : (U.comp J).comp (tw σ Q) = (V.comp T).comp (tw σ A) := by
    rw [comp_assoc,comp_assoc,← x.f,← y.e,← comp_assoc,← comp_assoc,c.rel]
  obtain ⟨W,w,u,v⟩ := factor σ c (c.left.after x.target) (c.right.after y.target) h
  have E := congrArg (fun F : K[X] => F.coeff 1) c.rel
  rw [II133.slope _ _ x.right.origin,II133.slope _ _ y.left.origin] at E
  have un : U.coeff 1 ≠ 0 := by
    intro e
    rw [e,mul_zero] at E
    exact mul_ne_zero y.lp (c.slope.resolve_left (not_not.mpr e)) E.symm
  have vn : V.coeff 1 ≠ 0 := by
    intro e
    rw [e,mul_zero] at E
    exact mul_ne_zero x.lq un E
  refine ⟨W,w,c.left.after x.left,c.right.after y.right,?_,?_,?_,?_⟩
  · rw [II133.slope _ _ x.left.origin]; exact mul_ne_zero x.lp un
  · rw [II133.slope _ _ y.right.origin]; exact mul_ne_zero y.lq vn
  · rw [comp_assoc,x.e,← comp_assoc,u,comp_assoc,comp]
  · rw [comp_assoc,y.f,← comp_assoc,v,comp_assoc,comp]
theorem nonzero (h : P.coeff 1 ≠ 0) : P ≠ 0 := by rintro rfl; simp at h
theorem invariants (x : Pair σ L J P Q) (y : Pair σ L T A B)
    (c : Common Q A U V) :
    (V.comp B).coeff 1 / (U.comp P).coeff 1 = Q.coeff 1 / P.coeff 1 * (B.coeff 1 / A.coeff 1) ∧
    (V.comp B).natDegree * P.natDegree * A.natDegree =
    (U.comp P).natDegree * Q.natDegree * B.natDegree := by
  obtain ⟨W,w⟩ := join x y c
  constructor
  · have E := congrArg (fun F : K[X] => F.coeff 1) c.rel
    rw [II133.slope _ _ x.right.origin,II133.slope _ _ y.left.origin] at E
    rw [div_mul_div_comm,div_eq_div_iff w.lp (mul_ne_zero x.lp y.lp),
      II133.slope _ _ y.right.origin,II133.slope _ _ x.left.origin]
    linear_combination -B.coeff 1 * P.coeff 1 * E
  · have E := congrArg natDegree c.rel
    rw [natDegree_comp,natDegree_comp] at E ⊢
    calc
      _ = V.natDegree * A.natDegree * (P.natDegree * B.natDegree) := by ring
      _ = _ := by rw [← E]; ring
theorem powers [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] (x : Pair σ L J P Q)
    (n : ℕ) :
    ∃ T A B, Pair σ L T A B ∧ B.coeff 1 / A.coeff 1 = (Q.coeff 1 / P.coeff 1)^(n+1) ∧
      B.natDegree * P.natDegree^(n+1) = A.natDegree * Q.natDegree^(n+1) := by
  induction n with
  | zero => exact ⟨J,P,Q,x,by simp,by simp [mul_comm]⟩
  | succ n ih =>
    obtain ⟨T,A,B,y,r,d⟩ := ih
    obtain ⟨U,V,c⟩ := common p x.right y.left (Or.inl (nonzero x.lq))
    obtain ⟨W,w⟩ := join x y c
    obtain ⟨e,f⟩ := invariants x y c
    refine ⟨W,_,_,w,?_,?_⟩
    · rw [e,r,pow_succ' _ (n+1)]
    · apply Nat.eq_of_mul_eq_mul_left (y.left.positive (nonzero y.lp))
      rw [pow_succ _ (n+1),pow_succ _ (n+1)]
      calc
        _ = (V.comp B).natDegree * P.natDegree * A.natDegree * P.natDegree^(n+1) := by ring
        _ = (U.comp P).natDegree * Q.natDegree * (B.natDegree * P.natDegree^(n+1)) := by rw [f]; ring
        _ = _ := by rw [d]; ring
