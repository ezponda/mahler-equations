import Core.Return222
import Core.Loss197
noncomputable section
namespace II226
open II222 II107 II195 Polynomial
variable {K : Type} [Field K] [CharZero K] {q : ℕ}
theorem leading (P : Polynomial K) (z : K) (nz : z ≠ 0) (np : P ≠ 0)
    (j : ℕ) (le : j ≤ P.rootMultiplicity z) :
    (euler^[j] P).eval z ≠ 0 ↔ j = P.rootMultiplicity z := by
  induction j generalizing P with
  | zero =>
    change ¬ P.IsRoot z ↔ _
    rw [← rootMultiplicity_pos np]
    omega
  | succ j ih =>
    have root := (rootMultiplicity_pos np).mp (by omega : 0 < P.rootMultiplicity z)
    have nd : derivative P ≠ 0 := by
      intro h
      have e := eq_C_of_derivative_eq_zero h
      apply np
      rw [e]
      rw [e] at root
      simpa [IsRoot] using root
    have ne := mul_ne_zero (X_ne_zero (R := K)) nd
    have m : (euler P).rootMultiplicity z = P.rootMultiplicity z - 1 := by
      rw [euler,rootMultiplicity_mul ne,rootMultiplicity_eq_zero (by simp [IsRoot,nz]),
        zero_add,derivative_rootMultiplicity_of_root root]
    rw [Function.iterate_succ_apply,ih (euler P) ne (by omega),m]
    omega

theorem index (hq : 2 ≤ q) : Function.Injective (fun a : ℕ × Lab q => q^a.1*a.2.val) := by
  have cmp (i h : ℕ) (a b : Lab q) (e : q^i*a.val = q^h*b.val) : h ≤ i := by
    by_contra! hlt
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [pow_add,pow_succ,mul_assoc,mul_assoc] at e
    have d := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < q) i) e
    have c := a.property.2
    rw [d] at c
    have := (Nat.coprime_mul_iff_left.mp c).1
    simp at this
    omega
  rintro ⟨i,a⟩ ⟨h,b⟩ e
  have eq := le_antisymm (cmp h i b a e.symm) (cmp i h a b e)
  subst h
  exact Prod.ext rfl (Subtype.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < q) i) e))

variable [Algebra K ℂ]
def point (q : ℕ) (x : K) (h : ℕ) (n : Lab q) := x^(q^h*n.val)
theorem inj (hq : 2 ≤ q) (x : K) (hx : disk x) :
    Function.Injective (fun a : ℕ × Lab q => point q x a.1 a.2) := by
  intro a b e
  have E := congrArg (fun z => ‖algebraMap K ℂ z‖) e
  simp only [point,map_pow,norm_pow] at E
  exact index hq ((pow_right_strictAnti₀ hx.1 hx.2).injective E)
end II226
