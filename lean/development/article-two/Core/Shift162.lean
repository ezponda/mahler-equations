import Core.Return161
noncomputable section
namespace II162
open II150 II151 MvPolynomial
variable {l : ℕ} [hp : Fact l.Prime]
    {K L : Type} [Field K] [NormedField L] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {j : K →+* L}
    {Ω E : Type} [Field Ω] [Field E] (s : Columns l j G)

def trans (k : Fin s.dim → Ω) : MvPolynomial (Fin s.dim) Ω →+* MvPolynomial (Fin s.dim) Ω :=
  (MvPolynomial.aeval (R:=Ω) (plus s MvPolynomial.X (MvPolynomial.C ∘ k))).toRingHom

theorem eval_trans (f : Ω →+* E) (x : Fin s.dim → E) (k : Fin s.dim → Ω)
    (P : MvPolynomial (Fin s.dim) Ω) :
    eval₂Hom f x (trans s k P) = eval₂Hom f (plus s x (f ∘ k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [trans]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,ih,map_mul]
    have a : eval₂Hom f x ∘ X = x := by ext; simp
    have b : eval₂Hom f x ∘ (C ∘ k) = f ∘ k := by ext; simp
    simp only [trans,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,plusMap,a,b]
    simp

theorem surj (k : Fin s.dim → Ω) : Function.Surjective (trans s k) := by
  let a := (X : Fin s.dim → MvPolynomial (Fin s.dim) Ω)
  let b := (C ∘ k : Fin s.dim → MvPolynomial (Fin s.dim) Ω)
  have ha : trans s k ∘ a = plus s a b := by funext i; simp [a,b,trans]
  have hb : trans s k ∘ b = b := by funext i; simp [b,trans]
  have ex (i : Fin s.dim) : ∃ q, trans s k q = X i := by
    let u := (s.index i).1
    let n := (s.index i).2
    refine ⟨(vec s a u - vec s b u).coeff n.val,?_⟩
    rw [← WittVector.map_coeff,map_sub,vecMap,vecMap,ha,hb]
    have eq : WittVector.truncate (s.len u) (vec s (plus s a b) u - vec s b u) =
        WittVector.truncate (s.len u) (vec s a u) := by
      rw [map_sub]
      change WittVector.truncate (s.len u) (vec s (coords s (vec s a + vec s b)) u) - _ = _
      rw [truncCoords,Pi.add_apply,map_add,add_sub_cancel_right]
    have e := congrArg (TruncatedWittVector.coeff n) eq
    rw [WittVector.coeff_truncate,WittVector.coeff_truncate] at e
    apply e.trans
    rw [vec,WittVector.coeff_mk,dite_eq_left n.isLt]
    exact congrArg a (s.index.symm_apply_apply i)
  intro P
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c,by simp [trans]⟩
  | add p q hp hq =>
    obtain ⟨v,rfl⟩ := hp
    obtain ⟨w,rfl⟩ := hq
    exact ⟨v+w,map_add ..⟩
  | mul_X p i hp =>
    obtain ⟨v,rfl⟩ := hp
    obtain ⟨w,hw⟩ := ex i
    exact ⟨v*w,by rw [map_mul,hw]⟩

private theorem stable {R : Type} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) (J : Ideal R)
    (h : J ≤ Ideal.comap f J) : Ideal.comap f J ≤ J := by
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    (IsNoetherian.wf (R:=R) (M:=R) inferInstance)
  induction J using wf.induction with
  | h J ih =>
    by_contra hn
    exact hn ((Ideal.comap_le_comap_iff_of_surjective f hf _ _).mp
      (ih (Ideal.comap f J) (lt_of_le_not_ge h hn) (Ideal.comap_mono h)))

theorem reflect (f : Ω →+* E) (x : Fin s.dim → E) (k : Fin s.dim → Ω)
    (h : ∀ P, eval₂Hom f x P = 0 → eval₂Hom f (plus s x (f ∘ k)) P = 0) :
    ∀ P, eval₂Hom f (plus s x (f ∘ k)) P = 0 ↔ eval₂Hom f x P = 0 := by
  intro P
  refine ⟨?_,h P⟩
  rw [← eval_trans]
  exact @stable _ _ _ (trans s k) (surj s k) (RingHom.ker (eval₂Hom f x))
    (fun Q hQ => (eval_trans s f x k Q).trans (h Q hQ)) P

end II162
