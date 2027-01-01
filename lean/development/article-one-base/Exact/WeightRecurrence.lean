import Exact.BandHit

/-! A triangular band recurrence with a common polynomial denominator.
The bound grows linearly with the weight even after clearing denominators. -/
noncomputable section
namespace ArticleI
open Polynomial
open Finset (range mem_range mul_sum sum_congr)
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V]

structure WeightRecurrence (a : ℕ → V →ₗ[K] Series) where
  D : ℕ → K[X]
  N : ℕ → V → K[X]
  L : ℕ
  C : ℕ
  nz : D 0 ≠ 0
  degD : ∀ i, (D i).natDegree ≤ L
  degN : ∀ i v, (N i v).natDegree ≤ C
  eq : ∀ w v, (D 0 : Series)*a w v = (N w v : Series) -
    ∑ i ∈ range w, (D (w-i) : Series)*a i v

variable {a : ℕ → V →ₗ[K] Series}

theorem bandClear (r : WeightRecurrence a) (w : ℕ) (v : V) :
    ∃ P : K[X], P.natDegree ≤ r.C + w*(2*r.L) ∧
      (r.D 0 : Series)^(w+1) * a w v = (P : Series) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    have prev (i : ℕ) : ∃ P : K[X], P.natDegree ≤ r.C + w*(2*r.L) ∧
        (i < w → (r.D 0 : Series)^w*((r.D (w-i) : Series)*a i v) = (P : Series)) := by
      by_cases hi : i < w
      · obtain ⟨Q,d,e⟩ := ih i hi
        refine ⟨((r.D 0)^(w-(i+1))*r.D (w-i))*Q,?_,fun _ => ?_⟩
        · apply natDegree_mul_le.trans
          apply (Nat.add_le_add (natDegree_mul_le.trans
            (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (r.degD 0)))
              (r.degD (w-i)))) d).trans
          have t : (w-(i+1))*r.L + (i+1)*r.L = w*r.L := by
            rw [← Nat.add_mul,Nat.sub_add_cancel hi]
          rw [Nat.succ_mul] at t
          nlinarith
        · rw [coe_mul,coe_mul,coe_pow,← e]
          conv_lhs => lhs;rw [show w = w-(i+1)+(i+1) from (Nat.sub_add_cancel hi).symm,pow_add]
          ring
      exact ⟨0,by simp,fun h => (hi h).elim⟩
    choose P d using prev
    refine ⟨(r.D 0)^w*r.N w v - ∑ i ∈ range w, P i,?_,?_⟩
    · apply (natDegree_sub_le _ _).trans
      refine max_le ?_ (natDegree_sum_le_of_forall_le _ P (fun i _ => (d i).1))
      apply natDegree_mul_le.trans
      apply (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (r.degD 0)))
        (r.degN w v)).trans
      nlinarith
    rw [pow_succ,mul_assoc,r.eq,mul_sub,mul_sum,coe_sub,coe_mul,coe_pow]
    congr 1
    change _ = Polynomial.coeToPowerSeries.ringHom (∑ i ∈ range w, P i)
    rw [map_sum]
    exact sum_congr rfl fun i hi => (d i).2 (mem_range.mp hi)

def polynomialBands : Submodule K Series where
  carrier := {u | ∃ P : K[X], u = (P : Series)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
    exact ⟨P+Q,(coe_add _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨P,rfl⟩
    exact ⟨c • P,(coe_smul _ _).symm⟩

theorem slowBound (r : WeightRecurrence a) {w j : ℕ} {v : V}
    (slow : a w v ∈ polynomialBands) (hit : PowerSeries.coeff j (a w v) ≠ 0) :
    j ≤ r.C + w*(2*r.L) := by
  obtain ⟨Q,h⟩ := slow
  obtain ⟨P,d,e⟩ := bandClear r w v
  rw [h,← coe_pow,← coe_mul] at e
  rw [h,coeff_coe] at hit
  have nq : Q ≠ 0 := fun z => hit (by rw [z,coeff_zero])
  rw [← coe_injective K e,natDegree_mul (pow_ne_zero _ r.nz) nq] at d
  exact (le_natDegree_of_ne_zero hit).trans (by omega)

theorem fastBound [FiniteDimensional K V] (r : WeightRecurrence a) :
    ∃ B L : ℕ, ∀ v, (∃ i, a i v ∉ polynomialBands) → ∀ n : ℕ, L ≤ n →
      ∃ i < B, ∃ j, n ≤ j ∧ j < n+L ∧ PowerSeries.coeff j (a i v) ≠ 0 := by
  apply BandCheck.uniform_hit a polynomialBands (fun P => ⟨P,rfl⟩)
  intro w
  refine ⟨r.D 0 ^ (w+1),r.C+w*(2*r.L),coe_eq_zero_iff.not.mpr (pow_ne_zero _ r.nz),?_⟩
  rw [coe_pow]
  exact bandClear r w
end ArticleI
