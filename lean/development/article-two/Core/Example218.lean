import Core.Nonperiod218
import Core.Apps204
noncomputable section
namespace II218
open II106 II177 Polynomial
local instance primeFiveExample218 : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Nonempty Input26 := ⟨⟨1,by decide⟩⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 5]
    [NormedAlgebra ℚ_[5] L] [Algebra (ZMod 5) C] [Algebra.IsAlgebraic (ZMod 5) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[5] L] [Algebra K ℂ]
include C in
theorem example26 (j : K →+* L) (α : K) (ha : 0 < ‖algebraMap K ℂ α‖)
    (hz : ‖algebraMap K ℂ α‖ < 1)
    (F : Input26 → Germ K) (sol : ∀ g, solves data26 () (1,0) g (F g)) :
    AlgebraicIndependent K (fun z : Label 4 (fun _ : Unit => Input26) =>
      value α (II105.hassePair 0 0 (F z.2.1)) z.2.2.1.val z.2.2.2) := by
  let x : K × K := (1,0)
  have H := (II204.main204 data26 (nodes x) j α (by decide) (by decide) (tests26 C) ha hz
    (by rintro i y (rfl : y = x); simp [x])
    (fun _ => F) (by rintro ⟨i,⟨y,h⟩⟩ g;change y = x at h;subst y;exact sol g)).1
    (longPivot data26 x α (by decide) (fun _ => rfl) (by
      intro i n hn
      simp [weight,x,liftP,data26,liftInt]))
  simpa only [Function.comp_def,valAt,coord,pow_zero,one_mul,value] using
    H.comp (coord x) (coordInj x)
theorem control26 (k : Type) [Field k] [CharP k 5] [IsAlgClosed k] :
    (∀ y : kˣ, (y:k) = 2 → ¬ II175.Periodic 4 y) ∧
    ∃ c : k, c ≠ 0 ∧ c - (X-2:k[X]).eval 0 * c - c^5 = 0 ∧
      Polynomial.C c - (X-2)*Polynomial.C c - (Polynomial.C c)^5 =
        -Polynomial.C c * X := by
  let h := ZMod.castHom (dvd_refl 5) k
  constructor
  · rintro y hy ⟨n,hn,e⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have f : (2:k)^4 = 1 := by simpa [map_ofNat] using congrArg h (show (2:ZMod 5)^4 = 1 by decide)
    have g := congrArg Units.val e
    rw [Units.val_pow_eq_pow_val,hy,pow_succ',pow_mul,f,one_pow] at g
    exact (by decide : (1:ZMod 5) ≠ 2) (h.injective (by simpa [map_ofNat] using g))
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (3:k) (by decide : 0 < 4)
  have p : c^5 = 3*c := by rw [pow_succ,hc]
  refine ⟨c,?_,?_,?_⟩
  · intro e
    rw [e,zero_pow (by decide : 4 ≠ 0)] at hc
    exact (by decide : (0:ZMod 5) ≠ 3) (h.injective (by simpa [map_ofNat] using hc))
  · rw [p,eval_sub,eval_X,eval_ofNat]; ring
  · rw [← map_pow,p,map_mul,map_ofNat]; ring
end II218
