import FilterConstruction
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.GCD.BigOperators

/-! Conversion from ordinary moments to the multiplicity at one. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

private def falling (k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ range k, (X - C (j : ℤ))

private theorem fallingDegree (k : ℕ) : (falling k).natDegree ≤ k := by
  unfold falling
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range k, (1 : ℕ) := sum_le_sum fun j _ =>
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    _ = k := by simp

private theorem fallingEval (n k : ℕ) :
    (falling k).eval (n : ℤ) = (n.descFactorial k : ℤ) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling,prod_range_succ,eval_mul,← falling,ih,Nat.descFactorial_succ]
    simp only [eval_sub,eval_X,eval_C,Nat.cast_mul]
    by_cases h : k ≤ n
    · rw [Nat.cast_sub h,mul_comm]
    · have z := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)
      simp [z]

theorem integerMomentsMultiplicity {m : ℕ} (e : Fin m → ℕ)
    (b : Fin m → ℤ) (c : ℤ)
    (mom : ∀ k < m, c * (0 : ℤ)^k + ∑ i, b i * (e i : ℤ)^k = 0) :
    (X-1)^m ∣ (C c + ∑ i, monomial (e i) (b i) : Polynomial ℤ) := by
  let P : Polynomial ℤ := C c + ∑ i, monomial (e i) (b i)
  have lin (Q : Polynomial ℤ) (bound : Q.natDegree < m) :
      c * Q.eval 0 + ∑ i, b i * Q.eval (e i : ℤ) = 0 := by
    conv_lhs => rw [Q.as_sum_range' m bound]
    simp only [Polynomial.eval_finsetSum,eval_monomial,mul_sum]
    rw [sum_comm (s := univ),← sum_add_distrib]
    apply sum_eq_zero
    intro k hk
    have eq := mom k (mem_range.mp hk)
    rw [show (∑ i, b i * (Q.coeff k * (e i : ℤ)^k)) =
        Q.coeff k * (∑ i, b i * (e i : ℤ)^k) by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    linear_combination Q.coeff k * eq
  have coefficients : X^m ∣ taylor 1 P := by
    rw [X_pow_dvd_iff]
    intro k hk
    have t := lin (falling k) ((fallingDegree k).trans_lt hk)
    rw [show (falling k).eval 0 = ((0:ℕ).descFactorial k : ℤ) from fallingEval 0 k] at t
    simp_rw [fallingEval,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at t
    have evalMon (n : ℕ) (z : ℤ) :
        (taylor 1 (monomial n z)).coeff k = z * (n.choose k : ℤ) := by
      rw [taylor_coeff,hasseDeriv_monomial,eval_monomial,one_pow,mul_one,mul_comm]
    have evalC : (taylor 1 (C c)).coeff k = c * ((0:ℕ).choose k : ℤ) := by
      rw [← monomial_zero_left,evalMon]
    have eq : (taylor 1 P).coeff k =
        c * ((0:ℕ).choose k : ℤ) + ∑ i, b i * ((e i).choose k : ℤ) := by
      simp only [P,map_add,map_sum,Polynomial.coeff_add,Polynomial.finsetSum_coeff,evalC,evalMon]
    have z : ((k.factorial : ℕ) : ℤ) * (taylor 1 P).coeff k = 0 := by
      rw [eq,mul_add,mul_sum]
      calc
        _ = c * ((k.factorial : ℤ) * ((0:ℕ).choose k : ℤ)) +
            ∑ i, b i * ((k.factorial : ℤ) * ((e i).choose k : ℤ)) := by
          congr 1
          · ring
          · apply sum_congr rfl
            intro i _
            ring
        _ = 0 := t
    exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast k.factorial_ne_zero)
  have h := map_dvd (taylorEquiv (-1 : ℤ)).toRingHom coefficients
  have back : taylor (-1 : ℤ) (taylor 1 P) = P :=
    (taylorEquiv (1:ℤ)).symm_apply_apply P
  change (taylor (-1 : ℤ) (X^m)) ∣ taylor (-1 : ℤ) (taylor 1 P) at h
  rw [back] at h
  change (X-1)^m ∣ P
  simpa only [taylor_X_pow,map_neg,map_one,sub_eq_add_neg] using h

end ArticleI.Manuscript

namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

private theorem finiteResidues (S : Finset ℕ) (m r : ℕ → ℕ)
    (cop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m i).Coprime (m j)) :
    ∃ a : ℕ, ∀ i ∈ S, a ≡ r i [MOD m i] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S notmem ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi j hj ne => cop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) ne)
    have h : (m p).Coprime (∏ j ∈ S, m j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact cop p (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun ep => notmem (ep ▸ hj))
    let v := Nat.chineseRemainder h (r p) a
    refine ⟨v.val,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact v.property.1
    · exact (v.property.2.of_dvd (dvd_prod_of_mem _ hi)).trans (ha i hi)

private theorem momentFilterDegree (count residue modulus constant : ℕ)
    (lt : residue < modulus) (b : Fin count → ℤ) :
    (momentFilter count residue modulus constant b).natDegree ≤ modulus*(count+1) := by
  unfold momentFilter
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply (Polynomial.natDegree_monomial_le _).trans
    have le : modulus*(i.val+1) ≤ modulus*count :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt i.isLt)
    calc
      residue + modulus*(i.val+1) ≤ modulus + modulus*count :=
        Nat.add_le_add (Nat.le_of_lt lt) le
      _ = modulus*(count+1) := by rw [Nat.mul_add, Nat.mul_one, add_comm]

/-- The sum of absolute values of the integer coefficients. -/
def filterMass (P : Polynomial ℤ) : ℕ := ∑ e ∈ P.support, (P.coeff e).natAbs

private theorem filterInResidue (count a M : ℕ) (mp : 0 < M) (lt : a < M) :
    ∃ P : Polynomial ℤ, 0 < P.coeff 0 ∧ (X-1)^count ∣ P ∧
      P.natDegree ≤ M*(count+1) ∧
      ∀ e ∈ P.support, e ≠ 0 → e % M = a % M := by
  obtain ⟨constant,b,hb,mom⟩ := residueIntegerMoments count a M mp
  let P := momentFilter count a M constant b
  have supp := momentFilter_support count a M constant mp b
  refine ⟨P,by rw [supp.1]; exact_mod_cast hb, ?_, momentFilterDegree _ _ _ _ lt _, supp.2⟩
  · apply integerMomentsMultiplicity
    intro k hk
    have eq := mom ⟨k,hk⟩
    by_cases zero : k = 0
    · subst k
      simp at eq ⊢
      have z : ((constant : ℤ) : ℚ) + ∑ i, (b i : ℚ) = 0 := by
        push_cast
        rw [eq]
        ring
      exact_mod_cast z
    · simp [zero] at eq ⊢
      exact_mod_cast eq

theorem integerResidueFilter (count : ℕ) (S : Finset ℕ) (modulus : ℕ → ℕ)
    (positive : ∀ p ∈ S, 0 < modulus p)
    (cop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (modulus i).Coprime (modulus j))
    : ∃ bound : ℕ, ∀ unit : ℕ → ℕ, (∀ p ∈ S, (unit p).Coprime (modulus p)) →
    ∃ P : Polynomial ℤ, 0 < P.coeff 0 ∧ (X-1)^count ∣ P ∧
      P.natDegree ≤ (∏ p ∈ S, modulus p)*(count+1) ∧ filterMass P ≤ bound ∧
      ∀ e ∈ P.support, e ≠ 0 → ∀ p ∈ S, e * unit p ≡ 1 [MOD modulus p] := by
  let M := ∏ p ∈ S, modulus p
  have mp : 0 < M := prod_pos positive
  have uniform (j : Fin M) := filterInResidue count j M mp j.isLt
  choose F hf using uniform
  refine ⟨∑ j : Fin M, filterMass (F j),?_⟩
  intro unit units
  have inv (p : S) : ∃ r : ℕ, r * unit p ≡ 1 [MOD modulus p] := by
    let x := Nat.chineseRemainder (units p p.property) 0 1
    obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp x.property.1
    exact ⟨k,by simpa [hk,mul_comm] using x.property.2⟩
  choose v hv using inv
  let r (p : ℕ) := if hp : p ∈ S then v ⟨p,hp⟩ else 0
  obtain ⟨a,ha⟩ := finiteResidues S modulus r cop
  let a₀ := a % M
  have reduced (p : ℕ) (hp : p ∈ S) : a₀ ≡ a [MOD modulus p] :=
    (Nat.mod_modEq a M).of_dvd (dvd_prod_of_mem _ hp)
  let j : Fin M := ⟨a₀,Nat.mod_lt _ mp⟩
  let P := F j
  have chosen := hf j
  refine ⟨P,chosen.1,chosen.2.1,chosen.2.2.1,?_,?_⟩
  · exact single_le_sum (f := fun i : Fin M => filterMass (F i))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  · intro e he nonzero p hp
    have congr : e ≡ a₀ [MOD modulus p] :=
      (show e ≡ a₀ [MOD M] from chosen.2.2.2 e he nonzero).of_dvd (dvd_prod_of_mem _ hp)
    apply ((congr.trans ((reduced p hp).trans (ha p hp))).mul_right _).trans
    simpa [r,hp] using hv ⟨p,hp⟩

end ArticleI.Manuscript

namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

/-- The box filter of §4, with the unit parts of the box step at the
primes in the alphabet. -/
theorem boxFilter (count N : ℕ)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) :
    ∃ bound : ℕ, ∀ height : ℕ, 0 < height →
    ∃ P : Polynomial ℤ, 0 < P.coeff 0 ∧ (X-1)^count ∣ P ∧
      P.natDegree ≤ (∏ p ∈ S, p^(N+1))*(count+1) ∧ filterMass P ≤ bound ∧
      ∀ e ∈ P.support, e ≠ 0 → ∀ p ∈ S,
        e * (height / p^height.factorization p) ≡ 1 [MOD p^(N+1)] := by
  have pos (p : ℕ) (hp : p ∈ S) : 0 < p^(N+1) := pow_pos (prime p hp).pos _
  have cop (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (ne : p ≠ q) :
      (p^(N+1)).Coprime (q^(N+1)) := by
    have nd : ¬ p ∣ q := fun d => ne (((Nat.dvd_prime (prime q hq)).mp d).resolve_left (prime p hp).ne_one)
    exact ((prime p hp).coprime_iff_not_dvd.mpr nd).pow _ _
  obtain ⟨bound,h⟩ := integerResidueFilter count S (fun p => p^(N+1)) pos cop
  refine ⟨bound,?_⟩
  intro height positive
  apply h (fun p => height/p^height.factorization p)
  · intro p hp
    apply (prime p hp).coprime_pow_of_not_dvd
    intro dv
    have bad := (Nat.dvd_div_iff_mul_dvd (show p ^ height.factorization p ∣ height from (prime p hp).pow_dvd_iff_le_factorization positive.ne' |>.mpr le_rfl)).mp dv
    exact Nat.pow_succ_factorization_not_dvd positive.ne' (prime p hp) (by simpa [pow_succ,mul_comm] using bad)

end ArticleI.Manuscript
