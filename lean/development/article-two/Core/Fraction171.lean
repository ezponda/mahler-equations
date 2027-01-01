import Core.Right171
namespace II171
open Polynomial II131 II140 II142 II143 II144
variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {P Q A B : K[X]}

theorem leftCancel (a : AdditiveEval P) (pn : P ≠ 0) (u : AdditiveEval A) (v : AdditiveEval B)
    (h : P.comp A = P.comp B) : A = B := by
  by_contra hn
  apply poscomp a (u.minus v) pn (sub_ne_zero.mpr hn)
  rw [a.rightSub,h,sub_self]

theorem scale (p : ℕ) [Fact p.Prime] [CharP K p] (a : AdditiveEval P) {c : K} (hc : c^p = c)
    (Z : K[X]) : P.comp (C c * Z) = C c * P.comp Z := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_mul,eval_C,eval_mul,eval_C,eval_comp]
  simp only [Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨j,rfl⟩ := II129.powers p P a hi
  have E : c^(p^j) = c := by
    clear hi
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih,hc]
  rw [← Finset.mul_sum,mul_pow,E]
  ring

def Commutes (σ : K ≃+* K) (L P Q : K[X]) : Prop :=
  ∃ U V : K[X], AdditiveEval U ∧ AdditiveEval V ∧ U ≠ 0 ∧
    U.comp (P.comp L) = V.comp (tw σ P) ∧ U.comp (Q.comp L) = V.comp (tw σ Q)

variable {a b : K} {σ : K ≃+* K}
theorem fraction (pa : AdditiveEval P) (qa : AdditiveEval Q) (pn : P ≠ 0) (qn : Q ≠ 0)
    (eq : Commutes σ (block p a b) P Q) (ha : a ≠ 0) (hb : b ≠ 0) (test : Test σ a)
    (torsion : ∀ t : K, t ≠ 0 → σ t = t → ∃ n : ℕ, 0 < n ∧ t^n = 1)
    (res : ∀ v : K, v = (σ v)^p → σ v = v) :
    ∃ c : K, c ≠ 0 ∧ c^p = c ∧ σ c = c ∧ Q = C c * P := by
  let L := block p a b
  have la : AdditiveEval L := by intro x y; simp [L,block,add_pow_char];ring
  obtain ⟨A,B,aa,bb,an,bn,rel⟩ := right p pa qa pn qn
  obtain ⟨U,V,h⟩ := common p aa bb (Or.inl an)
  obtain ⟨R,r,hu,hv⟩ := h.universal _ _ pa qa rel
  have rn : R ≠ 0 := by rintro rfl; simp [hu] at pn
  have un : U ≠ 0 := by rintro rfl; rw [hu,comp_zero,r.origin,map_zero] at pn; contradiction
  have vn : V ≠ 0 := by rintro rfl; rw [hv,comp_zero,r.origin,map_zero] at qn; contradiction
  obtain ⟨D,E,da,_,dn,d,e⟩ := eq
  have H : (U.comp L).comp (tw σ A) = (V.comp L).comp (tw σ B) := by
    apply leftCancel r rn ((h.left.after la).after (II143.add σ aa))
      ((h.right.after la).after (II143.add σ bb))
    apply leftCancel da dn (r.after ((h.left.after la).after (II143.add σ aa)))
      (r.after ((h.right.after la).after (II143.add σ bb)))
    simp only [← comp_assoc,← hu,← hv]
    rw [comp_assoc D P,comp_assoc D Q,d,e,comp_assoc,comp_assoc,← II143.comp,← II143.comp,rel]
  obtain ⟨J,ja,j1,j2⟩ := factor σ h (h.left.after la) (h.right.after la) H
  have slopes : U.coeff 1 ≠ 0 ∧ V.coeff 1 ≠ 0 := by
    rcases h.slope with u|v
    · exact ⟨u,fun z => vn (II144.inject (p:=p) (σ:=σ) (J:=J) (P:=U) (Q:=U)
        ⟨ja,h.left,h.left,u,u,j1,j1⟩ ha hb test h.right j2 z)⟩
    · exact ⟨fun z => un (II144.inject (p:=p) (σ:=σ) (J:=J) (P:=V) (Q:=V)
        ⟨ja,h.right,h.right,v,v,j2,j2⟩ ha hb test h.left j1 z),v⟩
  obtain ⟨c,cn,cp,cs,hc⟩ := II145.rigid (σ:=σ) (p:=p)
    ⟨ja,h.left,h.right,slopes.1,slopes.2,j1,j2⟩ ha hb test torsion res
  exact ⟨c,cn,cp,cs,by rw [hu,hv,hc,scale p r cp]⟩
end II171
