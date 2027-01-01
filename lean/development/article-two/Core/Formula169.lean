import Core.Return168
noncomputable section
namespace II169
open MvPolynomial II168
variable {G I Ω E : Type} [AddCommGroup G] [Field Ω] [Field E]
    (ι : Ω →+* E) (X : G → I → E) (Y : G → E)
    (inj : Function.Injective (eval₂Hom ι (X 0)))

private theorem substEval (θ : E ≃+* E) (σ : Ω ≃+* Ω) (comm : ∀ a, θ (ι a) = ι (σ a))
    (p : I → MvPolynomial I Ω) (y z : I → E)
    (h : ∀ i, θ (z i) = eval₂Hom ι y (p i)) (Q : MvPolynomial I Ω) :
    eval₂Hom ι y (eval₂Hom (MvPolynomial.C.comp σ.toRingHom) p Q) = θ (eval₂Hom ι z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [comm]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha => rw [map_mul,map_mul,map_mul,map_mul,ha]; simp [← h]

include inj in
theorem formula (hx : ∀ h i, ∃ p, ∀ k, X (k+h) i = eval₂Hom ι (X k) p)
    (hy : ∀ h, ∃ p, ∀ k, Y (k+h) = Y k + eval₂Hom ι (X k) p) :
    ∃ D : Motion G (MvPolynomial I Ω) E,
      ∀ h Q, D.ev (D.T h Q) = Polynomial.eval₂ (eval₂Hom ι (X h)) (Y h) Q := by
  choose p hp using hx
  choose b hb using hy
  let α (h : G) := eval₂Hom (MvPolynomial.C.comp (RingEquiv.refl Ω).toRingHom) (p h)
  let ε (k : G) := eval₂Hom ι (X k)
  have he (k h : G) (a : MvPolynomial I Ω) : ε k (α h a) = ε (k+h) a :=
    substEval ι (RingEquiv.refl E) (RingEquiv.refl Ω) (fun _ => rfl) _ _ _ (fun i => hp h i k) _
  have az (a : MvPolynomial I Ω) : α 0 a = a := inj (by
    change ε 0 _ = ε 0 _
    rw [he,add_zero])
  have aa (h k : G) (a : MvPolynomial I Ω) : α (h+k) a = α h (α k a) := inj (by
    change ε 0 _ = ε 0 _
    rw [he,he,he,add_assoc])
  have bz : b 0 = 0 := by
    apply inj
    rw [map_zero]
    exact add_left_cancel (show Y 0 + ε 0 (b 0) = Y 0 + 0 by
      rw [← show Y (0+0) = Y 0 + ε 0 (b 0) from hb 0 0,add_zero,add_zero])
  have ba (h k : G) : b (h+k) = b h + α h (b k) := by
    apply inj
    change ε 0 _ = ε 0 _
    rw [map_add,he]
    apply add_left_cancel (a:=Y 0)
    unfold ε
    rw [← hb,← add_assoc,hb k (0+h),hb h 0,add_assoc]
  let T (h : G) := Polynomial.eval₂RingHom (Polynomial.C.comp (α h))
    (Polynomial.X + Polynomial.C (b h))
  have tc h a : T h (Polynomial.C a) = Polynomial.C (α h a) := by simp [T]
  have tx h : T h Polynomial.X = Polynomial.X + Polynomial.C (b h) := by simp [T]
  have tz (P) : T 0 P = P := by
    induction P using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,ha,hb]
    | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,tc,tx,az,bz,map_zero,add_zero]
  have ta (h k : G) (P) : T (h+k) P = T h (T k P) := by
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,ha,hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul,map_pow,tc,tx,map_add,aa,ba,add_assoc]
  let B (h : G) : Polynomial (MvPolynomial I Ω) ≃+* Polynomial (MvPolynomial I Ω) :=
    { T h with
      invFun := T (-h)
      left_inv := fun P => by change T (-h) (T h P) = P; rw [← ta,neg_add_cancel,tz]
      right_inv := fun P => by change T h (T (-h) P) = P; rw [← ta,add_neg_cancel,tz] }
  have deg (h : G) (P) : (B h P).natDegree = P.natDegree := by
    have ai : Function.Injective (α h) := by
      intro a b e
      have u := congrArg (α (-h)) e
      rwa [← aa,← aa,neg_add_cancel,az,az] at u
    have e : B h P = (P.map (α h)).comp (Polynomial.X + Polynomial.C (b h)) := by
      change T h P = _
      induction P using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add,Polynomial.map_add,Polynomial.add_comp,ha,hb]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul,map_pow,tc,tx,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
          Polynomial.map_C,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.C_comp,Polynomial.X_comp]
    rw [e,Polynomial.natDegree_comp,Polynomial.natDegree_map_eq_of_injective ai,
      Polynomial.natDegree_X_add_C,mul_one]
  refine ⟨⟨Polynomial.eval₂RingHom (ε 0) (Y 0),B,tz,ta,deg⟩,?_⟩
  intro h Q
  change Polynomial.eval₂RingHom (ε 0) (Y 0) (T h Q) = Polynomial.eval₂RingHom (ε h) (Y h) Q
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,tc,tx,map_add,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C,Polynomial.eval₂_X,he,zero_add]
    rw [← show Y (0+h) = Y 0 + ε 0 (b h) from hb h 0,zero_add]
include inj in
theorem formulaPull (D : Motion G (MvPolynomial I Ω) E)
    (ev : ∀ h Q, D.ev (D.T h Q) = Polynomial.eval₂ (eval₂Hom ι (X h)) (Y h) Q)
    (F : G →+ G) (τ : E ≃+* E) (σ : Ω ≃+* Ω) (comm : ∀ a, τ (ι a)=ι (σ a))
    {l : ℕ} (hl : 1 < l)
    (hx : ∀ i, ∃ p, ∀ k, τ.symm (X (F k) i) = eval₂Hom ι (X k) p)
    (hy : ∃ a b : Ω, b ≠ 0 ∧ ∃ p, ∀ k, τ.symm (Y (F k)) =
      ι a * Y k + ι b * (Y k)^l + eval₂Hom ι (X k) p) : D.Pull F l := by
  choose p hp using hx
  obtain ⟨a,b,hb,r,hr⟩ := hy
  let α := eval₂Hom (MvPolynomial.C.comp σ.symm.toRingHom) p
  let Q : Polynomial (MvPolynomial I Ω) :=
    Polynomial.C (MvPolynomial.C a)*Polynomial.X +
    Polynomial.C (MvPolynomial.C b)*Polynomial.X^l + Polynomial.C r
  have hc (k : G) (c : MvPolynomial I Ω) :
      D.ev (D.T k (Polynomial.C (α c))) = τ.symm (D.ev (D.T (F k) (Polynomial.C c))) := by
    rw [ev,ev,Polynomial.eval₂_C,Polynomial.eval₂_C]
    exact substEval ι τ.symm σ.symm (fun u => by
      apply τ.injective
      rw [RingEquiv.apply_symm_apply,comm,RingEquiv.apply_symm_apply]) _ _ _ (fun i => hp i k) _
  have hq (k : G) : D.ev (D.T k Q) = τ.symm (D.ev (D.T (F k) Polynomial.X)) := by
    rw [ev,ev,Polynomial.eval₂_X,hr]
    simp [Q,Polynomial.eval₂_mul]
  have hi : Function.Injective (D.ev.comp Polynomial.C) := by
    intro x y he
    apply inj
    have e (u : MvPolynomial I Ω) : D.ev (Polynomial.C u) = eval₂Hom ι (X 0) u := by
      simpa only [D.apply_zero,Polynomial.eval₂_C] using ev 0 (Polynomial.C u)
    simpa only [RingHom.comp_apply,e] using he
  have hai := D.pull_inj α τ.symm hi (fun c => by
    simpa only [map_zero,D.apply_zero] using hc 0 c)
  apply D.pull F α Q τ.symm hc hq hai
  have nb : MvPolynomial.C b ≠ (0 : MvPolynomial I Ω) := by simp [hb]
  have deg : (Polynomial.C (MvPolynomial.C b : MvPolynomial I Ω)*Polynomial.X^l).natDegree = l :=
    by simp [nb]
  have low : (Polynomial.C (MvPolynomial.C a : MvPolynomial I Ω)*Polynomial.X).natDegree < l :=
    lt_of_le_of_lt (by simpa using (Polynomial.natDegree_mul_le (p:=Polynomial.C (MvPolynomial.C a : MvPolynomial I Ω)) (q:=Polynomial.X))) hl
  have mid := Polynomial.natDegree_add_eq_right_of_natDegree_lt (low.trans_eq deg.symm)
  unfold Q
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,mid,deg]
  rw [mid,deg,Polynomial.natDegree_C]
  omega
end II169
