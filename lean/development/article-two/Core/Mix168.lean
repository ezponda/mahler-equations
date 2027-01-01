import Core.Generic168
import Core.Extension166
noncomputable section
namespace II168
open MvPolynomial II166
variable {J Ω E : Type} [Field Ω] [Field E] {v n : ℕ}

def mix {J R : Type} [CommRing R] {v n : ℕ} (M : Matrix (Fin v) (Fin v) R)
    (x : (J × Fin v) × Fin n → R) (z : (J × Fin v) × Fin n) :=
  ∑ k, M z.1.2 k * x ((z.1.1,k),z.2)

theorem mixCancel {R : Type} [CommRing R] {M N : Matrix (Fin v) (Fin v) R}
    (h : M * N = 1) (x : (J × Fin v) × Fin n → R) : mix M (mix N x) = x := by
  funext z
  change M.mulVec (N.mulVec (fun i => x ((z.1.1,i),z.2))) z.1.2 = _
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

theorem mixInj (ι : Ω →+* E) (M : Matrix (Fin v) (Fin v) Ω) (inv : IsUnit M)
    (x : (J × Fin v) × Fin n → E)
    (inj : Function.Injective (eval₂Hom ι (mix (M.map ι) x))) :
    Function.Injective (eval₂Hom ι x) := by
  let I := (J × Fin v) × Fin n
  let W (N : Matrix (Fin v) (Fin v) Ω) := mix (N.map (C : Ω →+* MvPolynomial I Ω)) X
  have invM := (Matrix.isUnit_iff_isUnit_det M).mp inv
  have rel (N : Matrix (Fin v) (Fin v) Ω) (y : I → E) (i : I) :
      eval₂Hom ι y (W N i) = mix (N.map ι) y i := by
    simp [W,mix]
  have cancel (P : MvPolynomial I Ω) : bind₁ (W M) (bind₁ (W M⁻¹) P) = P := by
    have H (i : I) : bind₁ (W M) (W M⁻¹ i) = X i := by
      have mul : ((M⁻¹).map (C : Ω →+* MvPolynomial I Ω)) * M.map C = 1 := by
        exact (map_mul (C : Ω →+* MvPolynomial I Ω).mapMatrix M⁻¹ M).symm.trans
          (by rw [Matrix.nonsing_inv_mul _ invM,map_one])
      simpa [W,mix] using congrFun (mixCancel mul (X : I → MvPolynomial I Ω)) i
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,hp,show bind₁ (W M⁻¹) (X i) = W M⁻¹ i by simp,H]
  have ev (P : MvPolynomial I Ω) :
      eval₂Hom ι (mix (M.map ι) x) (bind₁ (W M⁻¹) P) = eval₂Hom ι x P := by
    rw [eval₂Hom_bind₁]
    have mul : ((M⁻¹).map ι) * M.map ι = 1 :=
      (map_mul ι.mapMatrix M⁻¹ M).symm.trans (by rw [Matrix.nonsing_inv_mul _ invM,map_one])
    simp only [rel,mixCancel mul]
  intro P Q e
  have H := inj ((ev P).trans (e.trans (ev Q).symm))
  exact (cancel P).symm.trans ((congrArg (bind₁ (W M)) H).trans (cancel Q))

theorem mixDense [Infinite Ω] (M : Matrix (Fin v) (Fin v) Ω) (inv : IsUnit M)
    (f g : ((J × Fin v) × Fin n → Ω) → (J × Fin v) × Fin n → Ω)
    (eq : ∀ y, mix M (f y) = g (mix M y)) (h : KDense f) : KDense g := by
  intro P van
  apply MvPolynomial.funext
  intro y
  rw [map_zero,← mixCancel (Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp inv)) y]
  refine h.pull (mix M) ?_ P ?_ _
  · intro z
    exact ⟨∑ k, C (M z.1.2 k) * X ((z.1.1,k),z.2),fun x => by simp [mix]⟩
  · rintro x ⟨r,hr,hx⟩
    apply van
    refine ⟨r,hr,?_⟩
    have e : Function.Semiconj (mix M) f g := eq
    rw [← e.iterate_right r x,hx]
    funext z
    simp [mix]

end II168
