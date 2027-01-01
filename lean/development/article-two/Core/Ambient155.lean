import Core.Lift155
import Core.Inc155
import Core.Expand155
import Core.FracFixed155
import Core.PolyFixed155
noncomputable section
namespace II155
open II150
abbrev R (C : Type) [Field C] := FractionRing (PowerSeries C)
abbrev E (C : Type) [Field C] := AlgebraicClosure (R C)
abbrev O (C : Type) [Field C] := AlgebraicClosure (RatFunc C)
variable (C : Type) [Field C]
structure Action (q : ℕ) where
  pos : 2 ≤ q
  f : R C →+* R C
  acts : ∀ y, f (algebraMap (PowerSeries C) _ y) =
      algebraMap (PowerSeries C) _ (PowerSeries.expand q (by have := pos; omega) y)
  τ : E C ≃+* E C
  ext : ∀ x, τ (algebraMap (R C) (E C) x) = algebraMap (R C) (E C) (f x)

theorem action (q : ℕ) (hq : 2 ≤ q) : Nonempty (Action C q) := by
  obtain ⟨f,h⟩ := frac C q hq
  obtain ⟨τ,e⟩ := extendAuto (A:=E C) f (alg q hq f h)
  exact ⟨⟨hq,f,h,τ,e⟩⟩

variable {C} {q : ℕ}
theorem Action.series (a : Action C q) (y : PowerSeries C) :
    a.τ (ps C y) = ps C (PowerSeries.expand q (by have := a.pos; omega) y) := by
  simp only [ps,RingHom.comp_apply,a.ext,a.acts]

theorem mulApp {B : Type} [Field B] (f g : B →+* B) (x : B) : (f*g) x = f (g x) := rfl
theorem Action.iter (a : Action C q) (n : ℕ) (y : PowerSeries C) :
    (a.f^n) (algebraMap (PowerSeries C) _ y) =
      algebraMap (PowerSeries C) _ (PowerSeries.expand (q^n)
        (pow_ne_zero _ (by have := a.pos; omega)) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mulApp,ih,a.acts]
    rw [← PowerSeries.expand_mul]; congr 3; exact (pow_succ' q n).symm

theorem Action.fixed [IsAlgClosed C] (a : Action C q) (n : ℕ) (hn : 0 < n)
    (x : E C) (hx : (a.τ.toRingHom^n) x = x) : ∃ c : C, x = ps C (PowerSeries.C c) := by
  have comm (z : R C) : (a.τ.toRingHom^n) (algebraMap (R C) (E C) z) =
      algebraMap (R C) (E C) ((a.f^n) z) := by
    clear hx hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ' a.f,mulApp,mulApp,ih]; exact a.ext _
  have bound : 2 ≤ q^n := (a.pos.trans (Nat.le_self_pow hn.ne' _))
  exact polyFixed ((algebraMap (PowerSeries C) (R C)).comp PowerSeries.C)
    _ _ comm (fracFixed _ bound _ (a.iter n)) x hx
