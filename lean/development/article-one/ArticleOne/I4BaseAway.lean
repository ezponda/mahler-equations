import ArticleOne.I4BasePlace
noncomputable section
namespace I4Base.Reduction
open NumberField
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K] {p a : ℕ}

abbrev Away (K : Type) [Field K] (a : ℕ) := Localization.Away (a : 𝓞 K)

def complex (τ : K →+* ℂ) (ha : 0 < a) : Away K a →+* ℂ :=
  IsLocalization.Away.lift (a : 𝓞 K) (g := τ.comp (algebraMap (𝓞 K) K))
    (by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne'))

theorem complexInt (τ : K →+* ℂ) (ha : 0 < a) (x : 𝓞 K) :
    complex τ ha (algebraMap (𝓞 K) (Away K a) x) = τ x :=
  IsLocalization.Away.lift_eq _ _ _

theorem faithful (τ : K →+* ℂ) (ha : 0 < a) : Function.Injective (complex τ ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,x,e⟩ := IsLocalization.Away.surj (a : 𝓞 K) z
  have t := congrArg (complex τ ha) e
  rw [map_mul,hz,zero_mul,complexInt] at t
  have f : x = 0 := RingOfIntegers.coe_injective (τ.injective (by simpa using t.symm))
  rw [f,map_zero] at e
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Away K a) (a : 𝓞 K)).pow n).mul_right_cancel
    (by rw [e,zero_mul])

structure Residual (K : Type) [Field K] (a p : ℕ) (z : Away K a) where
  k : Type
  [field : Field k]
  char : CharP k p
  red : Away K a →+* k
  onto : Function.Surjective red
  nz : red z ≠ 0

theorem reduce (hp : p.Prime) (ha : ¬ p ∣ a) {x : 𝓞 K}
    (hx : ¬ p ∣ (Algebra.norm ℤ x).natAbs)
    {z c : Away K a} (e : c*z = algebraMap (𝓞 K) (Away K a) x) :
    Nonempty (Residual K a p z) := by
  obtain ⟨Q,hq,eq⟩ := overPrime K hp
  let k := (𝓞 K) ⧸ Q
  letI : Field k := Ideal.Quotient.field Q
  letI : CharP k p := charOver Q eq
  let r : 𝓞 K →+* k := Ideal.Quotient.mk Q
  have u : IsUnit (r a) := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (mt (CharP.cast_eq_zero_iff k p a).mp ha)
  let f : Away K a →+* k := IsLocalization.Away.lift (a : 𝓞 K) u
  have lift (y : 𝓞 K) : f (algebraMap (𝓞 K) (Away K a) y) = r y :=
    IsLocalization.Away.lift_eq _ u y
  refine ⟨⟨k,inferInstance,f,?_,?_⟩⟩
  · intro y
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_,(lift w).trans hw⟩
  · intro t
    apply normSurvives r hx
    rw [← lift,e.symm,map_mul,t,mul_zero]
end I4Base.Reduction
