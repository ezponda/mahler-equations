import Core.Merged229
noncomputable section
namespace II229
open II228 PowerSeries Finset
open scoped Classical
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)
def low (x : K) (j : ℕ) (u : PolyRow K) :=
  ∀ n, (Polynomial.X-Polynomial.C x)^j ∣ u n
theorem criterion (x : K) (j : ℕ) (u : PolyRow K) :
    low x (j+1) u ↔ dual (C x + X) j u = 0 := by
  let z : PowerSeries K := C x + X
  have hz : z.constantCoeff = x := by simp [z]
  have hu : coeff 1 z ≠ 0 := by simp [z]
  constructor
  · intro h
    ext n f
    rw [read]
    obtain ⟨p,hp⟩ := h n
    rw [hp,map_mul (Polynomial.aeval _),map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
    change coeff j (((C x + X - C x)^(j+1)*_)*f) = 0
    rw [add_sub_cancel_left,mul_assoc]
    exact (X_pow_dvd_iff.mp (dvd_mul_right _ _)) j (by omega)
  · intro h n
    by_cases zero : u n = 0
    · rw [zero]; exact dvd_zero _
    apply (Polynomial.le_rootMultiplicity_iff zero).mp
    by_contra! p
    let r := (u n).rootMultiplicity x
    have le : r ≤ j := Nat.lt_succ_iff.mp p
    have e : dual z j u n (X^(j-r)) = 0 := by rw [show dual z j u = 0 from h];simp
    rw [read] at e
    have H := coeff_mul_X_pow (Polynomial.aeval z (u n)) (j-r) r
    rw [Nat.add_sub_of_le le] at H
    exact (order_eq_nat.mp (II196.localOrder x z hz hu _ zero)).1 (H.symm.trans e)

variable [Algebra K ℂ]
theorem stable (x : K) (hx : II222.disk x) (H : ℕ) (bound : Bound a H)
    (n : ℕ) (hn : H ≤ n) (j : ℕ) :
    low x j (merged a n) ↔ low x j (merged a H) := by
  cases j with
  | zero => simp [low]
  | succ j =>
    rw [criterion,criterion,← commute a _ j n,← commute a _ j H]
    apply depth a (C x + X) x hx.1 hx.2 (by simp) _ _ H bound n hn
    intro b hb
    obtain ⟨p,c,_⟩ := valid a 0 b (Finsupp.support_mapRange hb)
    exact ⟨p,c⟩
end II229
