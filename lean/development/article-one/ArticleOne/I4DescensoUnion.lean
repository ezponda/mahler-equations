import ArticleOne.I4DescensoTail
namespace I4Descenso.Fib
open Real Finset
open scoped Classical
noncomputable section

def idx (i j : ℕ) := (2*i+1)*2^j

theorem unique {i j k l : ℕ} (h : idx i j = idx k l) : i = k ∧ j = l := by
  unfold idx at h
  induction j generalizing l with
  | zero =>
    cases l with
    | zero => simp at h; omega
    | succ l => rw [pow_succ,← mul_assoc,pow_zero,mul_one] at h; omega
  | succ j ih =>
    cases l with
    | zero => rw [pow_succ,← mul_assoc,pow_zero,mul_one] at h; omega
    | succ l =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc] at h
      obtain ⟨rfl,rfl⟩ := ih (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h)
      exact ⟨rfl,rfl⟩

theorem decompose (n : ℕ) (hn : n ≠ 0) : ∃ i j, n = idx i j := by
  obtain ⟨j,_,⟨i,rfl⟩,e⟩ := Nat.exists_eq_two_pow_mul_odd hn
  exact ⟨i,j,e.trans (mul_comm _ _)⟩

def infiniteRows (T : Set ℕ) := {i | {j | idx i j ∈ T}.Infinite}

theorem canonical (T : Set ℕ) (tails : Tails (row T)) :
    ∃ (A : Finset ℕ) (N B : ℕ), 0 < N ∧ (A : Set ℕ) = infiniteRows T ∧
      ∀ i j, B ≤ idx i j → (idx i j ∈ T ↔ i ∈ A ∧ N ≤ j) := by
  obtain ⟨n,rows,tail⟩ := tails
  let A := (range n).filter fun i => idx i n ∈ T
  have mem (i j : ℕ) (hj : n ≤ j) : idx i j ∈ T ↔ i ∈ A := by
    have e := tail i j hj
    have hi := rows i
    rw [show i ∈ A ↔ i < n ∧ idx i n ∈ T from Finset.mem_filter.trans (and_congr Finset.mem_range Iff.rfl)]
    unfold idx
    unfold row at e hi
    by_cases h : i < n
    · simp [h]; split_ifs at e <;> simp_all
    · specialize hi (by omega) j
      split_ifs at hi <;> simp_all
  refine ⟨A,n+1,(2*n+1)*2^n+1,by omega,?_,?_⟩
  · ext i
    change i ∈ A ↔ {j | idx i j ∈ T}.Infinite
    constructor
    · intro hi
      exact (Set.Ici_infinite n).mono fun j hj => (mem i j hj).mpr hi
    · intro inf
      obtain ⟨j,hj,ge⟩ := inf.exists_gt n
      exact (mem i j ge.le).mp hj
  · intro i j h
    by_cases hj : n+1 ≤ j
    · simpa [hj] using mem i j (by omega)
    have large : n ≤ i := by
      by_contra! hi
      have := Nat.mul_le_mul (show 2*i+1 ≤ 2*n+1 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ n by omega))
      unfold idx at h
      omega
    have e := rows i large j
    unfold row at e
    unfold idx
    split_ifs at e <;> simp_all

theorem rayIff (i j k N : ℕ) :
    idx i j ∈ ray (idx k N) ↔ i = k ∧ N ≤ j := by
  constructor
  · rintro ⟨l,h⟩
    change idx k N * 2^l = idx i j at h
    have eq : idx k (N+l) = idx i j := by simpa [idx,pow_add,mul_assoc] using h
    obtain ⟨rfl,rfl⟩ := unique eq
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,le⟩
    exact ⟨j-N,by simp [idx,mul_assoc,← pow_add,Nat.add_sub_of_le le]⟩

end
end I4Descenso.Fib
