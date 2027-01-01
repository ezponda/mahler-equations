import Core.Return169
import Mathlib.Algebra.Polynomial.Expand

noncomputable section
namespace II174
open II106 II155 Polynomial
variable {C : Type} [Field C] {q : ℕ} (w : Setup C q) (m : ℕ) (hm : 0 < m)

def rho (hm : 0 < m) : RatFunc C →+* O C :=
  RatFunc.liftRingHom (eval₂RingHom w.world.c (w.world.x^m)) (by
    intro P hP
    apply mem_nonZeroDivisors_of_ne_zero
    intro h
    apply nonZeroDivisors.ne_zero hP
    apply (Polynomial.expand_eq_zero hm).mp
    apply w.world.transcendental
    rw [expand_eq_comp_X_pow,eval₂_comp,eval₂_pow,eval₂_X]
    exact h)

theorem rho_C (c : C) : rho w m hm (RatFunc.C c) = w.world.c c := by
  erw [rho,RatFunc.liftRingHom_C];simp

theorem rho_X : rho w m hm RatFunc.X = w.world.x^m := by
  erw [rho,RatFunc.liftRingHom_X];simp

theorem rho_rf (P : Polynomial C) : rho w m hm (II106.rf P) =
    P.eval₂ w.world.c (w.world.x^m) := by
  erw [II106.rf,rho,RatFunc.liftRingHom_algebraMap];rfl

theorem rho_sig (f : RatFunc C) :
    w.σ (rho w m hm f) = rho w m hm (II106.sig q f) := by
  have act (P : Polynomial C) :
      w.σ (rho w m hm (II106.rf P)) = rho w m hm (II106.rf (P.comp (X^q))) := by
    rw [rho_rf,rho_rf,eval₂_comp,eval₂_pow,eval₂_X]
    change w.σ.toRingHom _ = _
    have c : w.σ.toRingHom.comp w.world.c = w.world.c := RingHom.ext w.world.fix
    have e : w.σ.toRingHom w.world.x = w.world.x ^ q := w.world.move
    rw [hom_eval₂,c,map_pow,e,← pow_mul,← pow_mul,mul_comm q m]
  unfold II106.sig
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀,map_div₀,map_div₀,← act,← act]
  rfl

end II174
