import Core.Formula169
import Core.Group169
namespace II169
open MvPolynomial II168
variable {G I J Ω E : Type} [AddCommGroup G] [Field Ω] [Field E]
    [IsAlgClosed Ω] {l : ℕ} [Fact l.Prime] [CharP Ω l]

theorem independent (ι : Ω →+* E) (X : G → I → E) (Y : G → E)
    (inj : Function.Injective (eval₂Hom ι (X 0)))
    (hx : ∀ h i, ∃ p, ∀ k, X (k+h) i = eval₂Hom ι (X k) p)
    (hy : ∀ h, ∃ p, ∀ k, Y (k+h) = Y k + eval₂Hom ι (X k) p)
    (F : G →+ G) (τ : E ≃+* E) (σ : Ω ≃+* Ω) (comm : ∀ a, τ (ι a)=ι (σ a))
    (hl : 1 < l)
    (fx : ∀ i, ∃ p, ∀ k, τ.symm (X (F k) i) = eval₂Hom ι (X k) p)
    (fy : ∃ a b : Ω, b ≠ 0 ∧ ∃ p, ∀ k, τ.symm (Y (F k)) =
      ι a * Y k + ι b * (Y k)^l + eval₂Hom ι (X k) p)
    (π : G →+ (J → Ω))
    (dense : ∀ P : MvPolynomial J Ω,
      (∀ n, ∀ x ∈ level F n, MvPolynomial.eval (π x) P = 0) → P = 0)
    (V : AddSubgroup G) (p : V →+ Ω) (null : ∀ x : V, π x.val = 0)
    (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0)
    (lift : ∀ x : V, ∀ y : Ω, a*σ y + b*(σ y)^l = p x →
      ∃ z : V, p z = y ∧ F z.val = x.val)
    (pure : ∀ k : V, X k.val = X 0 ∧ Y k.val = Y 0 + ι (p k))
    (total : ∀ H : AddSubgroup G,
      (∀ P : MvPolynomial J Ω, (∀ x ∈ H, eval (π x) P = 0) → P = 0) →
      ∀ P : MvPolynomial (Option I) Ω,
      (∀ k ∈ H, eval₂Hom ι (fun o => o.elim (Y k) (X k)) P = 0) → P = 0) :
    Function.Injective (eval₂Hom ι (fun o : Option I => o.elim (Y 0) (X 0))) := by
  classical
  obtain ⟨D,ev⟩ := formula ι X Y inj hx hy
  have pull := formulaPull ι X Y inj D ev F τ σ comm hl fx fy
  have eC : D.ev.comp Polynomial.C = eval₂Hom ι (X 0) := by
    apply RingHom.ext
    intro c
    simpa only [D.apply_zero,Polynomial.eval₂_C,RingHom.comp_apply] using ev 0 (Polynomial.C c)
  have eX : D.ev Polynomial.X = Y 0 := by
    simpa only [D.apply_zero,Polynomial.eval₂_X] using ev 0 Polynomial.X
  have fiber (k : V) (Q) : D.ev (D.T k.val Q) =
      (Q.map (D.ev.comp Polynomial.C)).eval (D.ev Polynomial.X + ι (p k)) := by
    rw [ev,eC,eX,(pure k).1,(pure k).2,Polynomial.eval_map]
  let Z (k : G) (o : Option I) := o.elim (Y k) (X k)
  let e := optionEquivLeft Ω I
  have ep (k : G) (Q : Polynomial (MvPolynomial I Ω)) :
      D.ev (D.T k Q) = evalAt ι (Z k) Q := by
    rw [ev]
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add,map_add,ha,hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.eval₂_mul,Polynomial.eval₂_C,
        Polynomial.eval₂_pow,Polynomial.eval₂_X,map_mul,map_pow,evalAt_C,evalAt_X]
      rfl
  have ee (k : G) (P) : D.ev (D.T k (e P)) = eval₂Hom ι (Z k) P := by
    rw [ep]
    change eval₂Hom ι (Z k) (e.symm (e P)) = _
    rw [e.symm_apply_apply]
  intro P Q he
  by_contra ne
  have nz : P-Q ≠ 0 := sub_ne_zero.mpr ne
  have ez : D.ev (e (P-Q)) = 0 := by
    rw [← D.apply_zero (e (P-Q)),ee,map_sub]
    exact sub_eq_zero.mpr he
  have pr := D.projected F (by rw [eC]; exact inj)
    ⟨e (P-Q),(map_ne_zero_iff _ e.injective).mpr nz,ez⟩ pull π dense V p null σ a b ha hb lift ι fiber
  apply nz
  apply total D.stab pr
  intro k hk
  exact (ee k (P-Q)).symm.trans ((hk (e (P-Q))).mpr ez)
end II169
