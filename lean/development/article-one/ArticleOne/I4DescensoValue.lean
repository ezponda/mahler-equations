import ArticleOne.I4DescensoUnion
namespace I4Descenso.Fib
open Real Finset
open scoped Classical
noncomputable section

def ratTerm (T : Set ℕ) (n : ℕ) : ℚ := if n ∈ T then (n.fib : ℚ)⁻¹ else 0

theorem value (T : Set ℕ) (tails : Tails (row T)) :
    (infiniteRows T).Finite ∧ ∃ q : ℚ, HasSum (term T)
      (q - ((infiniteRows T).ncard:ℝ) * √5 / 2) := by
  obtain ⟨A,N,B,hN,eq,mem⟩ := canonical T tails
  have pos (i : ℕ) : 0 < idx i N := by unfold idx; positivity
  have ev (i : ℕ) : Even (idx i N) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    unfold idx
    rw [pow_succ,← mul_assoc,mul_comm _ 2]
    exact even_two_mul _
  choose q hq using fun i => translated _ (pos i) (ev i)
  let R := fun i => ray (idx i N)
  let d := fun n => ratTerm T n - ∑ i ∈ A, ratTerm (R i) n
  have same (n : ℕ) : (d n : ℝ) = term T n - ∑ i ∈ A, term (R i) n := by
    simp [d,ratTerm,term,apply_ite Rat.cast]
  have zero (n : ℕ) (hn : n ∉ range (B+1)) : (d n : ℝ) = 0 := by
    rw [same,sub_eq_zero]
    simp only [mem_range] at hn
    obtain ⟨i,j,rfl⟩ := decompose n (by omega)
    have h := mem i j (by omega)
    by_cases hi : i ∈ A
    · rw [sum_eq_single_of_mem i hi]
      · simp [term,R,rayIff,h,hi]
      · intro k _ hk
        simp [term,R,rayIff,Ne.symm hk]
    · rw [sum_eq_zero]
      · simp [term,h,hi]
      · intro k hk
        have ne : i ≠ k := fun e => hi (e.symm ▸ hk)
        simp [term,R,rayIff,ne]
  have fin : HasSum (fun n => (d n : ℝ)) (∑ n ∈ range (B+1), (d n : ℝ)) :=
    hasSum_sum_of_ne_finset_zero zero
  have rays := hasSum_sum (s := A) (f := fun i => term (R i))
    (a := fun i => (q i:ℝ)-√5/2) (fun i _ => by rw [← hq]; exact raySum _ (pos i) (ev i))
  rw [← eq,Set.ncard_coe_finset]
  refine ⟨A.finite_toSet, (∑ n ∈ range (B+1), d n) + ∑ i ∈ A, q i,?_⟩
  convert fin.add rays using 1
  · funext n
    rw [same,sub_add_cancel]
  · push_cast
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring

theorem algebraic (T : Set ℕ) (tails : Tails (row T)) :
    IsAlgebraic ℚ (∑' n, term T n) := by
  obtain ⟨_,q,h⟩ := value T tails
  rw [h.tsum_eq]
  have sq : IsAlgebraic ℚ (√5) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (5 : ℚ))
  have rat (x : ℚ) : IsIntegral ℚ (x:ℝ) := by
    simpa using (isAlgebraic_iff_isIntegral.mp (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) x))
  rw [isAlgebraic_iff_isIntegral]
  have h' := (rat q).sub ((rat ((infiniteRows T).ncard/2)).mul (isAlgebraic_iff_isIntegral.mp sq))
  push_cast at h'
  convert h' using 1
  ring
end
end I4Descenso.Fib
