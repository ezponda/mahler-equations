import Core.Statements
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed

namespace II105
open Filter

theorem powersAvoid {F : Type*} [NormedField F] {α : F}
    (hα : α ≠ 0) (ha : ‖α‖ < 1) (p : Polynomial F) (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (α^n) ≠ 0 := by
  let S := {z : F | p.IsRoot z}
  have hs : S.Finite := Polynomial.finite_setOfPred_isRoot hp
  let _ : Fintype S := hs.fintype
  have hh (r : S) : ∀ᶠ n : ℕ in atTop, α^n ≠ r.val := by
    by_cases hz : r.val = 0
    · exact Eventually.of_forall (fun n => hz ▸ pow_ne_zero n hα)
    have t : Tendsto (fun n : ℕ => α^n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha
    exact t.eventually (eventually_ne_nhds (Ne.symm hz))
  filter_upwards [eventually_all.mpr hh] with n hn
  intro h
  exact hn ⟨α^n,h⟩ rfl

theorem pivotEventually {B : Type*} [Fintype B] (q : ℕ) (hq : 2 ≤ q)
    (letters : B → Finset ℕ) (vertex : B → ℕ → Prop) (a : B → ℕ → Polynomial ℂ)
    (d : B → ℕ) (hd : ∀ b, d b ∈ letters b ∧ vertex b (d b) ∧ a b (d b) ≠ 0)
    (α : ℂ) (hα : α ≠ 0) (ha : ‖α‖ < 1) :
    ∀ᶠ h : ℕ in atTop, Pivot q letters vertex (fun b e x => (a b e).eval x) α h := by
  have hh (b : B) : ∀ᶠ n : ℕ in atTop, (a b (d b)).eval (α^n) ≠ 0 :=
    powersAvoid hα ha _ (hd b).2.2
  obtain ⟨H,hH⟩ := eventually_atTop.mp (eventually_all.mpr hh)
  filter_upwards [eventually_ge_atTop H] with h hh
  intro b i
  refine ⟨d b,(hd b).1,(hd b).2.1,fun n hn _ => hH _ ?_ b⟩
  have pl (k : ℕ) : k ≤ q^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hpos : 0 < q^k := pow_pos (by omega) _
      calc
        k+1 ≤ q^k+q^k := by omega
        _ = q^k*2 := by omega
        _ ≤ q^k*q := Nat.mul_le_mul_left _ hq
  exact hh.trans ((Nat.le_add_right h i).trans ((pl (h+i)).trans (Nat.le_mul_of_pos_right _ hn)))

end II105
