import FurtherStatements
import LabelledCoefficients

/-! Polynomial numerators with the degree required in §5 for
periodic seed coefficients multiplied by any fixed power of the index. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset
open scoped Classical

theorem thetaMul (f g : Series) : theta (f*g) = theta f*g + f*theta g := by
  apply PowerSeries.ext
  intro n
  simp only [theta,PowerSeries.coeff_mk,PowerSeries.coeff_mul,map_add,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro ij hij
  have he := congrArg (fun m : ℕ => (m:K)) (mem_antidiagonal.mp hij)
  push_cast at he
  rw [← he]
  ring

theorem thetaSub (f g : Series) : theta (f-g) = theta f - theta g := by
  apply PowerSeries.ext
  intro n
  simp [theta,mul_sub]

theorem thetaOne : theta 1 = 0 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [theta,PowerSeries.coeff_one,hn]

theorem thetaXpow (n : ℕ) :
    theta (PowerSeries.X^n) = (n:K) • PowerSeries.X^n := by
  apply PowerSeries.ext
  intro k
  by_cases h : k = n
  · subst k
    simp [theta]
  · simp [theta,PowerSeries.coeff_X_pow,h]

theorem thetaPow (f : Series) (n : ℕ) :
    theta (f^n) = (n:Series) * f^(n-1) * theta f := by
  induction n with
  | zero => simp [thetaOne]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ,thetaMul,ih]
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring

def thetaPoly (N : Polynomial K) : Polynomial K :=
  ∑ i ∈ N.support, Polynomial.monomial i ((i:K)*N.coeff i)

theorem thetaPoly_coeff (N : Polynomial K) (n : ℕ) :
    (thetaPoly N).coeff n = (n:K)*N.coeff n := by
  rw [thetaPoly,Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ N.support
  · rw [sum_eq_single_of_mem n hn]
    · simp
    · intro i _ ne
      simp [Polynomial.coeff_monomial,ne]
  · rw [Polynomial.notMem_support_iff.mp hn,mul_zero]
    apply sum_eq_zero
    intro i hi
    simp [Polynomial.coeff_monomial,show i ≠ n from fun eq => hn (eq ▸ hi)]

theorem thetaPoly_bound (N : Polynomial K) : (thetaPoly N).natDegree ≤ N.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [thetaPoly_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt hi,mul_zero]

theorem thetaPoly_coe (N : Polynomial K) : theta (N : Series) = (thetaPoly N : Series) := by
  apply PowerSeries.ext
  intro n
  simp [theta,thetaPoly_coeff]

theorem periodicWeightedNumerator (period : ℕ) (hp : 0 < period) (u : ℕ → K)
    (periodic : ∀ n : ℕ, 0 < n → u (n+period) = u n) (k : ℕ) :
    ∃ Q : Polynomial K, Q.natDegree ≤ (k+1)*period ∧
      (1 - PowerSeries.X^period)^(k+1) *
        euler k (PowerSeries.mk (fun n => if n = 0 then 0 else u n)) = (Q : Series) := by
  let f : Series := PowerSeries.mk (fun n => if n = 0 then 0 else u n)
  let D : Polynomial K := 1 - Polynomial.X^period
  let d : Series := (D : Series)
  have dd : d = 1-PowerSeries.X^period := by simp [d,D]
  rw [← dd]
  change ∃ Q : Polynomial K, Q.natDegree ≤ (k+1)*period ∧ d^(k+1) * euler k f = (Q : Series)
  have ddeg : D.natDegree ≤ period := by
    refine (Polynomial.natDegree_sub_le (1 : Polynomial K) (Polynomial.X^period)).trans ?_
    simp
  induction k with
  | zero =>
    simpa [euler,dd,f] using LabelledCoefficients.periodicDegreeZero period hp u periodic
  | succ k ih =>
    obtain ⟨N,bN,eq⟩ := ih
    let Q := D*thetaPoly N - Polynomial.C ((k+1 : ℕ) : K)*thetaPoly D*N
    refine ⟨Q,?_,?_⟩
    · have h1 := (Polynomial.natDegree_mul_le : (D*thetaPoly N).natDegree ≤ _ + _)
      have h2 := (Polynomial.natDegree_mul_le :
        (Polynomial.C ((k+1 : ℕ) : K)*thetaPoly D*N).natDegree ≤ _ + _)
      have h3 := (Polynomial.natDegree_mul_le :
        (Polynomial.C ((k+1 : ℕ) : K)*thetaPoly D).natDegree ≤ _ + _)
      rw [Polynomial.natDegree_C,zero_add] at h3
      have h4 := Polynomial.natDegree_sub_le (p := D*thetaPoly N)
        (q := Polynomial.C ((k+1 : ℕ) : K)*thetaPoly D*N)
      have h5 := thetaPoly_bound N
      have h6 := thetaPoly_bound D
      change Q.natDegree ≤ (k+1+1)*period
      rw [Nat.add_mul,one_mul]
      change Q.natDegree ≤ _ at h4
      omega
    · have step := congrArg theta eq
      rw [thetaMul,thetaPow,thetaPoly_coe,Nat.add_sub_cancel] at step
      have rearranged := congrArg (d * ·) step
      have rhs : (Q : Series) = d * theta (N : Series) -
          (PowerSeries.C ((k+1 : ℕ) : K)) * theta d * (N : Series) := by
        simp only [Q,d,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,← thetaPoly_coe]
      have es : euler (k+1) f = theta (euler k f) := Function.iterate_succ_apply' theta k f
      rw [rhs,es,pow_succ]
      rw [← rearranged,eq.symm,show theta d = (thetaPoly D : Series) from thetaPoly_coe D]
      simp only [map_natCast]
      rw [pow_succ d k]
      ring

end ArticleI.Manuscript

namespace ArticleI.Manuscript
open scoped Classical

/-- A filter period divisible by the conductor times the dilation
clears the regular seed, with the exact numerator degree budget. -/
theorem periodicDilateNumerator (conductor s H : ℕ) (hs : 0 < s) (hH : 0 < H)
    (divides : conductor*s ∣ H) (u : ℕ → K)
    (periodic : ∀ n : ℕ, u (n+conductor) = u n) (k : ℕ) :
    ∃ Q : Polynomial K, Q.natDegree ≤ (k+1)*H ∧
      (1-PowerSeries.X^H)^(k+1) *
        V s (euler k (PowerSeries.mk (fun n => if n = 0 then 0 else u n))) =
      (Q : Series) := by
  let f : Series := PowerSeries.mk (fun n => if n = 0 then 0 else u n)
  let v (n : ℕ) := if s ∣ n then u (n/s) else 0
  have vperiod : ∀ n, 0 < n → v (n+H) = v n := by
    obtain ⟨t,ht⟩ := divides
    have Hs : H = s * (conductor*t) := by rw [ht]; ring
    rintro n -
    have dv : s ∣ H := ⟨conductor*t,Hs⟩
    unfold v
    by_cases h : s ∣ n
    · rw [if_pos ((Nat.dvd_add_iff_left dv).mp h),if_pos h,Hs,Nat.add_mul_div_left _ _ hs]
      have repeatPeriod (j : ℕ) : u (n / s + conductor*j) = u (n/s) := by
        induction j with
        | zero => simp
        | succ j ih => rw [Nat.mul_succ,← add_assoc,periodic,ih]
      exact repeatPeriod t
    · rw [if_neg h,if_neg (fun e => h ((Nat.dvd_add_iff_left dv).mpr e))]
  have vf : (PowerSeries.mk (fun n => if n = 0 then 0 else v n) : Series) = V s f := by
    apply PowerSeries.ext
    intro n
    by_cases hn : n = 0
    · simp [hn,V,f]
    · by_cases ns : s ∣ n
      · have : n/s ≠ 0 := by
          intro h
          have eq := Nat.div_mul_cancel ns
          rw [h,zero_mul] at eq
          exact hn eq.symm
        simp only [V,v,f,PowerSeries.coeff_mk,if_neg hn,if_pos ns,if_neg this]
      · simp [V,v,hn,ns]
  obtain ⟨Q,bq,hq⟩ := periodicWeightedNumerator H hH v vperiod k
  rw [vf,eulerDilate] at hq
  let c : K := (s:K)^k
  have cn : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hs.ne')
  refine ⟨c⁻¹ • Q,(Polynomial.natDegree_smul_le _ _).trans bq,?_⟩
  have e := congrArg (c⁻¹ • ·) hq
  rw [← Polynomial.coe_smul, mul_smul_comm,smul_smul,inv_mul_cancel₀ cn,one_smul] at e
  exact e

end ArticleI.Manuscript

namespace ArticleI.Manuscript
open Finset
open scoped Classical
variable {ι : Type}

/-- Cancellation for the regular copies assigned to one position.
Each element of I is a labelled occurrence, even if its parameters repeat. -/
theorem clearPeriodicPosition
    (I : Finset ι) (H budget : ℕ) (hH : 0 < H) (W : Polynomial K)
    (period dilate order : ι → ℕ) (u : ι → ℕ → K)
    (positive : ∀ i ∈ I, 0 < dilate i)
    (divides : ∀ i ∈ I, period i * dilate i ∣ H)
    (per : ∀ i ∈ I, ∀ n : ℕ, u i (n+period i) = u i n)
    (cap : ∑ i ∈ I, (order i+1) ≤ budget) :
    ∃ Q : Polynomial K, Q.natDegree ≤ budget*H + W.natDegree ∧
      ((1-PowerSeries.X^H)^budget * (W : Series)) *
        ∏ i ∈ I, V (dilate i) (euler (order i)
          (PowerSeries.mk (fun n => if n = 0 then 0 else u i n))) = (Q : Series) := by
  let f (i : ι) : Series := V (dilate i) (euler (order i)
    (PowerSeries.mk (fun n => if n = 0 then 0 else u i n)))
  have data (i : ι) (hi : i ∈ I) := periodicDilateNumerator (period i)
    (dilate i) H (positive i hi) hH (divides i hi) (u i) (per i hi) (order i)
  choose N nb eq using data
  let P (i : ι) := if hi : i ∈ I then N i hi else 0
  let D : Polynomial K := 1-Polynomial.X^H
  have dd : D.natDegree ≤ H := by
    refine (Polynomial.natDegree_sub_le (1 : Polynomial K) (Polynomial.X^H)).trans ?_
    simp
  have rep (i : ι) (hi : i ∈ I) : (D : Series)^(order i+1) * f i = (P i : Series) := by
    simpa [f,D,P,hi] using eq i hi
  have num (i : ι) (hi : i ∈ I) : (P i).natDegree ≤ (order i+1)*H := by
    simpa [P,hi] using nb i hi
  obtain ⟨Q,hQ,bQ⟩ :=
    LabelledCoefficients.clearPosition I D W budget H f P (fun i => order i+1) dd cap rep num
  exact ⟨Q,bQ,by simpa [D,f] using hQ⟩

end ArticleI.Manuscript
