import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Core.Powers129
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Group.Irreducible.Lemmas
namespace II130
open MvPolynomial II129
variable {K I : Type} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
theorem linear (p : ℕ) [hp : Fact p.Prime] [CharP K p] (root : ∀ a : K, ∃ b, b^p = a)
    (H : AddSubgroup (I → K)) (P : MvPolynomial I K) (irr : Irreducible P)
    (pos : 0 < P.totalDegree) (zero : ∀ x ∈ H, eval x P = 0)
    (least : ∀ Q : MvPolynomial I K, (∀ x ∈ H, eval x Q = 0) →
      Q.totalDegree < P.totalDegree → Q = 0) :
    ∃ i, (axis P i).coeff 1 ≠ 0 := by
  obtain ⟨decomp,supp⟩ := decomposition p H P pos zero least
  by_contra! h
  choose r hr using root
  let Q : MvPolynomial I K := ∑ i, ∑ n ∈ (axis P i).support,
    C (r ((axis P i).coeff n)) * X i ^ (n / p)
  have he : P = Q^p := by
    apply MvPolynomial.funext
    intro x
    unfold Q
    rw [decomp,map_pow,map_sum,sum_pow_char]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def,map_sum,sum_pow_char]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨j,rfl⟩ := supp i n hn
    cases j with
    | zero =>
      rw [pow_zero] at hn
      exact False.elim (Polynomial.mem_support_iff.mp hn (h i))
    | succ j =>
      rw [map_mul,eval_C,map_pow (eval x),eval_X,mul_pow,hr,← pow_mul,
        Nat.div_mul_cancel (dvd_pow_self p (Nat.succ_ne_zero j))]
  exact not_irreducible_pow hp.out.ne_one (he ▸ irr : Irreducible (Q^p))
theorem hypersurface [IsAlgClosed K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (H : AddSubgroup (I → K)) (P : MvPolynomial I K) (irr : Irreducible P)
    (locus : ∀ x, x ∈ H ↔ eval x P = 0) :
    (∀ x, eval x P = ∑ i, (axis P i).eval (x i)) ∧
    (∀ i n, n ∈ (axis P i).support → ∃ j : ℕ, n = p^j) ∧
    ∃ i, (axis P i).coeff 1 ≠ 0 := by
  have principal (Q : MvPolynomial I K) (h : ∀ x ∈ H, eval x Q = 0) : P ∣ Q := by
    have pr : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr (irreducible_iff_prime.mp irr)
    rw [← Ideal.mem_span_singleton]
    have eq := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) (Ideal.span {P})
    rw [← eq,mem_vanishingIdeal_iff]
    intro x hx
    exact h x ((locus x).mpr ((mem_zeroLocus_iff.mp hx) P (Ideal.subset_span (by simp))))
  have zero := fun x => (locus x).mp
  have pos : 0 < P.totalDegree := by
    by_contra! e
    have q := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero e)
    have z := zero 0 H.zero_mem
    rw [q,eval_C] at z
    exact irr.ne_zero (q.trans (by rw [z,map_zero]))
  have least (Q : MvPolynomial I K) (h : ∀ x ∈ H, eval x Q = 0)
      (b : Q.totalDegree < P.totalDegree) : Q = 0 := by
    obtain ⟨R,rfl⟩ := principal Q h
    by_cases a : R = 0
    · simp [a]
    rw [totalDegree_mul_of_isDomain irr.ne_zero a] at b
    omega
  obtain ⟨u,v⟩ := decomposition p H P pos zero least
  exact ⟨u,v,linear p (fun a => IsAlgClosed.exists_pow_nat_eq a hp.out.pos) H P irr pos zero least⟩
