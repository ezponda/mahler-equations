import Exact.RationalCoordinates
import Exact.Norm

/-! Polynomial cost of one integer clearing the entire prefix. First
descend integrality from the algebraic field to rational coefficients,
then use the convolution formula before any choice of filter. -/
noncomputable section
namespace ArticleI
open PowerSeries
open scoped Classical
variable {S : Alphabet} {f g : Series}

def integerThrough (f : Series) (m H : ℕ) :=
  ∀ i ≤ H, ∃ d : ℤ, (m:K)*coeff i f = d

def polynomialClearing (f : Series) (k : ℕ) :=
  ∃ d : ℕ, ∀ w : ℕ, 2 ≤ w → ∃ m : ℕ, 0 < m ∧ m ≤ w^d ∧ integerThrough f m (w^k)

theorem rationalInteger {L : IntermediateField ℚ K} {y : L} {q : ℚ} {m : ℕ}
    (e : y.val = algebraMap ℚ K q) (h : IsIntegral ℤ ((m:L)*y)) :
    ∃ d : ℤ, (m:K)*y.val = d := by
  have int : IsIntegral ℤ ((m:ℚ)*q) := by
    apply (isIntegral_algebraMap_iff (R:=ℤ) (A:=ℚ) (B:=K)).mp
    rw [map_mul,map_natCast,← e]
    simpa using h.map L.val
  obtain ⟨d,a⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  refine ⟨d,?_⟩
  have b := congrArg (algebraMap ℚ K) a
  simpa [e] using b.symm

theorem clearSolution (hf : SolutionOn S f) (rat : rationalCoefficients f) (k : ℕ) :
    polynomialClearing f k := by
  obtain ⟨s,a,wt⟩ := growthSolution hf
  obtain ⟨L,fin,D,B,hd,_,lift⟩ := commonField s
  refine ⟨D*a*(k+1)*2,fun w hw => ?_⟩
  let t := Nat.log 2 w
  have p := Nat.log_pos (by decide : 1 < 2) hw
  have b : w^k < 2^((t+1)*(k+1)) := by
    rw [pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : w > 0) (Nat.le_succ k))
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w) (Nat.succ_ne_zero k))
  let n := a*((t+1)*(k+1))
  refine ⟨D^n,pow_pos hd _,?_,fun i hi => ?_⟩
  · have cost : D ≤ 2^D := Nat.lt_two_pow_self.le
    have e : D*n ≤ t*(D*a*(k+1)*2) := by
      have l : t+1 ≤ t*2 := by unfold t;omega
      unfold n
      calc
        _ ≤ D*(a*(t*2*(k+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ l))
        _ = _ := by ring
    calc
      _ ≤ (2^D)^n := Nat.pow_le_pow_left cost n
      _ = 2^(D*n) := (pow_mul _ _ _).symm
      _ ≤ 2^(t*(D*a*(k+1)*2)) := Nat.pow_le_pow_right (by decide) e
      _ = (2^t)^(D*a*(k+1)*2) := pow_mul _ _ _
      _ ≤ w^(D*a*(k+1)*2) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  obtain ⟨y,ey,h⟩ := lift _ _ (wt _ i (hi.trans_lt b))
  obtain ⟨q,hq⟩ := rat i
  have z : IsIntegral ℤ (((D^n:ℕ):L)*y) := by rw [Nat.cast_pow];exact h.1
  rw [← ey]
  exact rationalInteger (ey.trans hq) z

theorem integerMul {m n H : ℕ} (a : integerThrough f m H) (b : integerThrough g n H) :
    integerThrough (f*g) (m*n) H := by
  intro i hi
  let t := Finset.antidiagonal i
  have h (x : ℕ × ℕ) (hx : x ∈ t) :
      ∃ d : ℤ, (m:K)*n*(coeff x.1 f * coeff x.2 g) = d := by
    have e := Finset.mem_antidiagonal.mp hx
    obtain ⟨u,eu⟩ := a x.1 (by omega)
    obtain ⟨v,ev⟩ := b x.2 (by omega)
    exact ⟨u*v,by rw [mul_mul_mul_comm,eu,ev,Int.cast_mul]⟩
  choose! d e using h
  refine ⟨∑ x ∈ t, d x,?_⟩
  rw [coeff_mul,Nat.cast_mul,Finset.mul_sum,Int.cast_sum]
  exact Finset.sum_congr rfl e

theorem clearMul {k : ℕ} (a : polynomialClearing f k) (b : polynomialClearing g k) :
    polynomialClearing (f*g) k := by
  obtain ⟨d,u⟩ := a
  obtain ⟨e,v⟩ := b
  refine ⟨d+e,fun w hw => ?_⟩
  obtain ⟨m,pm,bm,cm⟩ := u w hw
  obtain ⟨n,pn,bn,cn⟩ := v w hw
  exact ⟨_,Nat.mul_pos pm pn,by rw [pow_add];exact Nat.mul_le_mul bm bn,integerMul cm cn⟩

theorem clearAdd {k : ℕ} (a : polynomialClearing f k) (b : polynomialClearing g k) :
    polynomialClearing (f+g) k := by
  obtain ⟨d,u⟩ := a
  obtain ⟨e,v⟩ := b
  refine ⟨d+e,fun w hw => ?_⟩
  obtain ⟨m,pm,bm,cm⟩ := u w hw
  obtain ⟨n,pn,bn,cn⟩ := v w hw
  refine ⟨_,Nat.mul_pos pm pn,by rw [pow_add];exact Nat.mul_le_mul bm bn,fun i hi => ?_⟩
  obtain ⟨x,ex⟩ := cm i hi
  obtain ⟨y,ey⟩ := cn i hi
  refine ⟨n*x+m*y,?_⟩
  rw [map_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,← ex,← ey]
  ring
end ArticleI
