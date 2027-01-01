import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.PowerSeries.Expand
noncomputable section
namespace II118
open Finset WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]
def lowerSum (p n : ℕ) (z : ℕ → R) :=
  ∑ i ∈ range n, (p:R)^i*z i^(p^(n-i))
theorem formula (n : ℕ) (z : WittVector p R) :
    ghostComponent n z = lowerSum p n z.coeff + (p:R)^n * z.coeff n := by
  rw [ghostComponent_apply,wittPolynomial,MvPolynomial.aeval_sum,sum_range_succ]
  simp [lowerSum,MvPolynomial.aeval_monomial]

theorem improve (ψ : R →+* R) (h : ∀ a, (p:R) ∣ ψ a - a^p)
    (n : ℕ) (z : WittVector p R) :
    (p:R)^(n+1) ∣ ψ (ghostComponent n z) - lowerSum p (n+1) z.coeff := by
  rw [ghostComponent_apply,wittPolynomial,MvPolynomial.aeval_sum,map_sum,lowerSum,← sum_sub_distrib]
  apply dvd_sum
  intro i hi
  have l := mem_range.mp hi
  have v := dvd_sub_pow_of_dvd_sub (h (z.coeff i)) (n-i)
  have e : (p:R)^(n+1) = (p:R)^i * (p:R)^(n-i+1) := by rw [← pow_add];congr 1;omega
  rw [e]
  simp only [MvPolynomial.aeval_monomial]
  simp [show n+1-i=n-i+1 by omega,pow_succ' p,← mul_sub]
  rw [← pow_mul] at v
  exact mul_dvd_mul (dvd_refl _) v

variable (p) (ψ : R →+* R)
def digit (x : R) (n : ℕ) : R :=
  Nat.strongRecOn n fun m ih =>
    Function.invFun (fun y : R => (p:R)^m * y)
      (ψ^[m] x - lowerSum p m (fun i => if h : i < m then ih i h else 0))
def vector (x : R) := WittVector.mk p (digit p ψ x)
theorem digit_eq (x : R) (n : ℕ) :
    digit p ψ x n = Function.invFun (fun y : R => (p:R)^n*y)
      (ψ^[n] x - lowerSum p n (digit p ψ x)) := by
  conv_lhs => unfold digit; rw [Nat.strongRecOn_eq]
  congr 2
  unfold lowerSum
  apply sum_congr rfl
  intro i hi
  simp only [dite_eq_left (mem_range.mp hi)]
  rfl

theorem ghost (h : ∀ a, (p:R) ∣ ψ a - a^p) (x : R) (n : ℕ) :
    ghostComponent n (vector p ψ x) = ψ^[n] x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have l : (p:R)^n ∣ ψ^[n] x - lowerSum p n (digit p ψ x) := by
      cases n with
      | zero => simp
      | succ n =>
        have a := improve ψ h n (vector p ψ x)
        rw [ih n (by omega),← Function.iterate_succ_apply' ψ] at a
        exact a
    obtain ⟨y,e⟩ := l
    rw [formula,vector,coeff_mk,digit_eq p ψ x n]
    have eq := Function.invFun_eq (f:=fun y : R => (p:R)^n*y)
      (b:=ψ^[n] x - lowerSum p n (digit p ψ x)) ⟨y,e.symm⟩
    exact add_eq_of_eq_sub' eq
variable [IsDomain R] [CharZero R]
theorem injective {z w : WittVector p R} (e : ∀ n, ghostComponent n z = ghostComponent n w) : z = w := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a : lowerSum p n z.coeff = lowerSum p n w.coeff := by
      unfold lowerSum
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi)]
    have b := e n
    rw [formula,formula,a] at b
    exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (add_left_cancel b)

def lift (h : ∀ a, (p:R) ∣ ψ a - a^p) : R →+* WittVector p R where
  toFun := vector p ψ
  map_zero' := by
    apply injective
    intro n;rw [ghost p ψ h,map_zero]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
  map_one' := by
    apply injective
    intro n;rw [ghost p ψ h,map_one]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_one]
  map_add' x y := by
    apply injective
    intro n;rw [map_add,ghost p ψ h,ghost p ψ h,ghost p ψ h]
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  map_mul' x y := by
    apply injective
    intro n;rw [map_mul,ghost p ψ h,ghost p ψ h,ghost p ψ h]
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_mul]

theorem shift (h : ∀ a, (p:R) ∣ ψ a - a^p) (x : R) :
    lift p ψ h (ψ x) = WittVector.frobenius (lift p ψ h x) := by
  apply injective
  intro n
  rw [ghostComponent_frobenius]
  exact (ghost p ψ h _ n).trans ((Function.iterate_succ_apply ψ n x).symm.trans (ghost p ψ h _ _).symm)
theorem mapGhost {S : Type} [CommRing S] (f : R →+* S) (z : WittVector p R) (n : ℕ) :
    ghostComponent n (WittVector.map f z) = f (ghostComponent n z) := by
  rw [formula,formula,lowerSum,lowerSum,map_add,map_sum,map_mul,map_pow,map_natCast]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_pow,map_pow,map_natCast];rfl

theorem frobCompat {S : Type} [CommRing S] (f : R →+* S) (z : WittVector p R) :
    WittVector.map f (WittVector.frobenius z) = WittVector.frobenius (WittVector.map f z) := by
  ext n
  simp [WittVector.coeff_frobenius,WittVector.map_coeff,MvPolynomial.map_aeval]
  rw [show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]
  rfl
theorem reducedShift {S : Type} [CommRing S] [CharP S p] (f : R →+* S)
    (h : ∀ a, (p:R) ∣ ψ a - a^p) (x : R) (n : ℕ) :
    f ((lift p ψ h (ψ x)).coeff n) = f ((lift p ψ h x).coeff n)^p := by
  rw [shift,← map_coeff,frobCompat,coeff_frobenius_charP,map_coeff]

def truncated (h : ∀ a, (p:R) ∣ ψ a - a^p) (n : ℕ) : R →+* TruncatedWittVector p n R :=
  (WittVector.truncate n).comp (lift p ψ h)
theorem truncCoeff (h : ∀ a, (p:R) ∣ ψ a - a^p) (x : R) (n : ℕ) (i : Fin n) :
    TruncatedWittVector.coeff i (truncated p ψ h n x) = (lift p ψ h x).coeff i.val :=
  coeff_truncate (lift p ψ h x) i

theorem seriesLift {S : Type} [CommRing S] [CharP S p] (f : R →+* S)
    (ker : ∀ x : R, f x = 0 → (p:R) ∣ x) (fix : ∀ x : S, x^p=x)
    (F : PowerSeries R) : (p:PowerSeries R) ∣ PowerSeries.expand p hp.out.ne_zero F - F^p := by
  have e : _root_.frobenius S p = RingHom.id S := by ext x;exact fix x
  have a : PowerSeries.map f (PowerSeries.expand p hp.out.ne_zero F - F^p) = 0 := by
    rw [map_sub,map_pow,PowerSeries.map_expand]
    have b := PowerSeries.map_frobenius_expand p hp.out.ne_zero (f:=PowerSeries.map f F)
    rw [e,PowerSeries.map_id] at b
    exact sub_eq_zero.mpr b
  let G := PowerSeries.expand p hp.out.ne_zero F - F^p
  have b (n : ℕ) : (p:R) ∣ PowerSeries.coeff n G := by
    apply ker
    rw [← PowerSeries.coeff_map,a,map_zero]
  choose y hy using b
  refine ⟨PowerSeries.mk y,?_⟩
  ext n
  rw [← map_natCast (PowerSeries.C (R:=R)),PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
  exact hy n
open PowerSeries
local instance psZero : CharZero (PowerSeries R) where
  cast_injective := by
    intro m n e
    have h := congrArg (PowerSeries.constantCoeff (R:=R)) e
    rw [map_natCast,map_natCast] at h
    exact Nat.cast_injective (R:=R) h
def expandRing (R : Type) [CommRing R] (q : ℕ) (hq : q ≠ 0) :=
  (PowerSeries.expand (R:=R) q hq).toRingHom
variable {S : Type} [CommRing S] [CharP S p] (f : R →+* S)
    (ker : ∀ x : R, f x = 0 → (p:R) ∣ x) (fix : ∀ x : S, x^p=x)
include ker fix in
theorem seriesGhost (F : PowerSeries R) (n : ℕ) :
    ghostComponent n (lift p (expandRing R p hp.out.ne_zero) (seriesLift p f ker fix) F) =
       PowerSeries.expand (p^n) (pow_ne_zero _ hp.out.ne_zero) F := by
  refine (ghost p _ (seriesLift p f ker fix) F n).trans ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [pow_succ' p]
    exact (PowerSeries.expand_mul p hp.out.ne_zero (p^n) (pow_ne_zero _ hp.out.ne_zero) F).symm
include ker fix in
theorem commutes (F : PowerSeries R) (q : ℕ) (hq : q ≠ 0) :
    let l := lift p (expandRing R p hp.out.ne_zero) (seriesLift p f ker fix)
    l (PowerSeries.expand q hq F) = WittVector.map (expandRing R q hq) (l F) := by
  intro l
  apply injective
  intro n
  unfold l
  rw [mapGhost,seriesGhost p f ker fix,seriesGhost p f ker fix]
  change _ = PowerSeries.expand q hq _
  rw [← PowerSeries.expand_mul _ (pow_ne_zero n hp.out.ne_zero) q hq,← PowerSeries.expand_mul q hq _ (pow_ne_zero n hp.out.ne_zero)]
  simp only [mul_comm (p^n) q]
