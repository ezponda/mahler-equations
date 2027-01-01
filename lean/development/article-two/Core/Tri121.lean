import Core.Ghost118
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
noncomputable section
namespace II121
open WittVector II118 Finset
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
def low (n : ℕ) (x : WittVector p R) := WittVector.mk p fun i => if i < n then x.coeff i else 0
theorem truncLow (n : ℕ) (x : WittVector p R) : truncate n (low n x) = truncate n x := by
  ext i
  simp [coeff_truncate,low,i.isLt]
theorem mapLow (f : R →+* S) (n : ℕ) (x : WittVector p R) :
    WittVector.map f (low n x) = low n (WittVector.map f x) := by
  ext i
  by_cases e : i < n <;> simp [low,e]
theorem ghostDiff {n : ℕ} {x y : WittVector p R} (e : truncate n x = truncate n y) :
    ghostComponent n x - ghostComponent n y = (p:R)^n * (x.coeff n - y.coeff n) := by
  have a : lowerSum p n x.coeff = lowerSum p n y.coeff := by
    apply sum_congr rfl
    intro i hi
    have eq := congrArg (TruncatedWittVector.coeff ⟨i,mem_range.mp hi⟩) e
    rw [coeff_truncate,coeff_truncate] at eq
    rw [show x.coeff i = y.coeff i from eq]
  rw [formula,formula,a,mul_sub]; ring
theorem add0 [IsDomain R] [CharZero R] (n : ℕ) (x y : WittVector p R) :
    (x+y).coeff n = x.coeff n + y.coeff n + (low n x + low n y).coeff n := by
  have a := ghostDiff (n:=n) (x:=x+y) (y:=low n x + low n y) (by simp only [map_add,truncLow])
  rw [map_add,map_add,add_sub_add_comm,ghostDiff (truncLow n x).symm,ghostDiff (truncLow n y).symm,
    ← mul_add] at a
  have b := mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) a
  simpa [low] using (sub_eq_iff_eq_add.mp b.symm)

theorem mul0 [IsDomain R] [CharZero R] (n : ℕ) (x y : WittVector p R) :
    (x*y).coeff n = ghostComponent n x * y.coeff n + (x * low n y).coeff n := by
  have a := ghostDiff (n:=n) (x:=x*y) (y:=x * low n y) (by simp only [map_mul,truncLow])
  rw [map_mul,map_mul,← mul_sub,ghostDiff (truncLow n y).symm,mul_left_comm] at a
  have b := mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) a
  simpa [low] using (sub_eq_iff_eq_add.mp b.symm)
variable {I : Type} [Fintype I]
theorem row0 [IsDomain R] [CharZero R] (n : ℕ) (b y : I → WittVector p R) :
    (∑ i, b i * y i).coeff n = (∑ i, ghostComponent n (b i) * (y i).coeff n)
      + (∑ i, b i * low n (y i)).coeff n := by
  have a := ghostDiff (n:=n) (x:=∑ i, b i * y i) (y:=∑ i, b i * low n (y i))
    (by simp only [map_sum,map_mul,truncLow])
  rw [map_sum,map_sum,← sum_sub_distrib] at a
  apply sub_eq_iff_eq_add.mp
  apply mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  rw [← a,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_mul,← mul_sub,ghostDiff (truncLow n (y i)).symm,mul_left_comm]
  simp [low]
theorem generic {J : Type} (z : J → WittVector p R) :
    ∃ (f : MvPolynomial (J × ℕ) ℤ →+* R) (y : J → WittVector p (MvPolynomial (J × ℕ) ℤ)),
      ∀ i, WittVector.map f (y i) = z i := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) (fun u => (z u.1).coeff u.2),
    fun i => WittVector.mk p (fun n => MvPolynomial.X (i,n)),fun i => ?_⟩
  ext n;rw [map_coeff,coeff_mk,MvPolynomial.eval₂Hom_X']

theorem add (n : ℕ) (x y : WittVector p R) :
    (x+y).coeff n = x.coeff n + y.coeff n + (low n x + low n y).coeff n := by
  obtain ⟨f,z,h⟩ := generic (fun i : Bool => if i then x else y)
  have e := congrArg f (add0 n (z true) (z false))
  simp only [map_add,← map_coeff,mapLow,h] at e
  simpa using e
theorem row (n : ℕ) (b y : I → WittVector p R) :
    (∑ i, b i * y i).coeff n = (∑ i, ghostComponent n (b i) * (y i).coeff n)
      + (∑ i, b i * low n (y i)).coeff n := by
  obtain ⟨f,z,h⟩ := generic (fun i : Bool × I => if i.1 then b i.2 else y i.2)
  have e := congrArg f (row0 n (fun i => z (true,i)) (fun i => z (false,i)))
  simp only [map_add,map_sum,map_mul,← map_coeff,mapLow,← mapGhost,h] at e
  simpa using e

theorem reduced [CharP R p] (x : WittVector p R) (n : ℕ) :
    ghostComponent n x = x.coeff 0 ^ p^n := by
  rw [ghostComponent_apply,wittPolynomial,MvPolynomial.aeval_sum,sum_eq_single 0]
  · simp [MvPolynomial.aeval_monomial]
  · intro j _ hj
    simp [MvPolynomial.aeval_monomial,CharP.cast_eq_zero,zero_pow hj]
  · simp
open MvPolynomial
def vars (p n : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {J : Type} (i : J) :
    WittVector p (MvPolynomial (J × Fin n) R) :=
  WittVector.mk p fun m => if h : m < n then X (i,⟨m,h⟩) else 0
def values {J : Type} (n : ℕ) (y : J → WittVector p R) (u : J × Fin n) :=
  (y u.1).coeff u.2
theorem evVars {J : Type} (n : ℕ) (y : J → WittVector p R) (i : J) :
    WittVector.map (eval (values n y)) (vars p n R i) = low n (y i) := by
  ext m
  by_cases h : m < n <;> simp [vars,low,h,values]
theorem polyRow [CharP R p] (n : ℕ) (b : I → WittVector p R) :
    ∃ Q : MvPolynomial (I × Fin n) R, ∀ y : I → WittVector p R,
      (∑ i, b i * y i).coeff n = (∑ i, (b i).coeff 0 ^ p^n * (y i).coeff n)
        + eval (values n y) Q := by
  refine ⟨(∑ i, WittVector.map C (b i) * vars p n R i).coeff n,fun y => ?_⟩
  have e (i : I) : WittVector.map (eval (values n y)) (WittVector.map C (b i)) = b i := by
    ext; simp
  rw [row,← map_coeff]
  simp only [map_sum,map_mul,e,evVars,reduced]
theorem polyAdd (p n : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :
    ∃ P : MvPolynomial (Bool × Fin n) R, ∀ y : Bool → WittVector p R,
      (y true + y false).coeff n = (y true).coeff n + (y false).coeff n
        + eval (values n y) P := by
  refine ⟨(vars p n R true + vars p n R false).coeff n,fun y => ?_⟩
  rw [add,← map_coeff,map_add,evVars,evVars]
theorem shift [CharP R p] (x : WittVector p R) :
    (p • x).coeff 0 = 0 ∧ ∀ n : ℕ, (p • x).coeff (n+1) = x.coeff n ^ p := by
  constructor
  · simpa [nsmul_eq_mul,mul_comm] using (mul_pow_charP_coeff_zero x (by decide : 0 < 1))
  · intro n
    simpa [nsmul_eq_mul,mul_comm] using (mul_pow_charP_coeff_succ x (m:=n) (n:=1))
