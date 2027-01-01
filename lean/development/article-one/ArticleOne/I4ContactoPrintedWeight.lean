import Exact.PrivateWeights

open Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- The private weight in the printed division, with zero-based coordinates. -/
def printedPrivateWeight {r : ℕ} (d : ℕ) (v : Fin r → ℕ) : ℕ :=
  (d+2)^r * (∑ i, v i) + ∑ i, v i*(d+2)^(r-1-i.val)

private def digits {r : ℕ} (B : ℕ) (v : Fin r → ℕ) : ℕ :=
  ∑ i, v i*B^(r-1-i.val)

private theorem digits_bound {r d B : ℕ} (pB : 0 < B) (v : Fin r → ℕ)
    (degree : (∑ i, v i) ≤ d) : digits B v ≤ d*B^(r-1) := by
  unfold digits
  calc
    _ ≤ ∑ i, v i*B^(r-1) := sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    _ = (∑ i, v i)*B^(r-1) := (Finset.sum_mul _ _ _).symm
    _ ≤ d*B^(r-1) := Nat.mul_le_mul_right _ degree

theorem printedPrivateWeight_decreasesDegree {r d : ℕ} (pr : 0 < r)
    {u v : Fin r → ℕ} (cap : (∑ i, u i) ≤ d) (drop : (∑ i, u i) < ∑ i, v i) :
    printedPrivateWeight d u < printedPrivateWeight d v := by
  let B := d+2
  have pB : 0 < B := by unfold B; omega
  have step : B^(r-1)*B = B^r := by rw [← pow_succ, show r-1+1 = r by omega]
  have lt : digits B u < B^r := by
    calc
      _ ≤ d*B^(r-1) := digits_bound pB u cap
      _ < B*B^(r-1) := Nat.mul_lt_mul_of_pos_right (by unfold B; omega) (by positivity)
      _ = B^r := by rw [mul_comm,step]
  change B^r*(∑ i, u i)+digits B u < B^r*(∑ i, v i)+digits B v
  calc
    _ < B^r*(∑ i, u i)+B^r := Nat.add_lt_add_left lt _
    _ = B^r*((∑ i, u i)+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ B^r*(∑ i, v i) := Nat.mul_le_mul_left _ drop
    _ ≤ _ := Nat.le_add_right _ _

private theorem digits_tail_lt {r B d : ℕ} (pB : 0 < B) (db : d < B)
    (u : Fin r → ℕ) (cap : (∑ i, u i) ≤ d) (j : Fin r) :
    (∑ i ∈ univ.filter (j < ·), u i*B^(r-1-i.val)) < B^(r-1-j.val) := by
  by_cases room : j.val+1 < r
  · have expo : r-1-(j.val+1)+1 = r-1-j.val := by omega
    calc
      _ ≤ ∑ i ∈ univ.filter (j < ·), u i*B^(r-1-(j.val+1)) := by
        apply sum_le_sum
        intro i hi
        have lt : j.val < i.val := (mem_filter.mp hi).2
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (∑ i ∈ univ.filter (j < ·), u i)*B^(r-1-(j.val+1)) := (Finset.sum_mul _ _ _).symm
      _ ≤ d*B^(r-1-(j.val+1)) := Nat.mul_le_mul_right _
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => Nat.zero_le (u i))).trans cap)
      _ < B*B^(r-1-(j.val+1)) := Nat.mul_lt_mul_of_pos_right db (by positivity)
      _ = _ := by rw [mul_comm,← pow_succ,expo]
  · have empty : univ.filter (j < ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have lt : j.val < i.val := (mem_filter.mp hi).2
      have := i.isLt
      omega
    rw [empty,sum_empty]
    positivity

theorem printedPrivateWeight_decreasesLex {r d : ℕ}
    {u v : Fin r → ℕ} (cap : (∑ i, u i) ≤ d)
    (same : (∑ i, u i) = ∑ i, v i) (j : Fin r)
    (agree : ∀ i < j, u i = v i) (drop : u j < v j) :
    printedPrivateWeight d u < printedPrivateWeight d v := by
  let B := d+2
  let before := univ.filter (· < j)
  let after := univ.filter (j < ·)
  have pB : 0 < B := by unfold B; omega
  have notAfter : j ∉ after := by simp [after]
  have disjoint : Disjoint before (insert j after) := by
    apply disjoint_left.mpr
    intro i hi h
    have lt := (mem_filter.mp hi).2
    rcases mem_insert.mp h with e|ar
    · exact lt_irrefl _ (e ▸ lt)
    · exact (mem_filter.mp ar).2.not_gt lt
  have cover : before ∪ insert j after = univ := by
    ext i
    simp only [mem_union,mem_insert,before,after,mem_filter,mem_univ,true_and,iff_true]
    exact lt_trichotomy i j
  have cut (w : Fin r → ℕ) : digits B w =
      (∑ i ∈ before,w i*B^(r-1-i.val)) + (w j*B^(r-1-j.val)+∑ i ∈ after,w i*B^(r-1-i.val)) := by
    unfold digits
    rw [← cover,sum_union disjoint,sum_insert notAfter]
  have pre : (∑ i ∈ before,u i*B^(r-1-i.val)) =
      ∑ i ∈ before,v i*B^(r-1-i.val) :=
    sum_congr rfl fun i hi => by rw [agree i (mem_filter.mp hi).2]
  have tail := digits_tail_lt pB (show d < B by unfold B; omega) u cap j
  change B^r*(∑ i, u i)+digits B u < B^r*(∑ i, v i)+digits B v
  rw [same,cut u,cut v,pre]
  apply Nat.add_lt_add_left
  apply Nat.add_lt_add_left
  calc
    _ < u j*B^(r-1-j.val)+B^(r-1-j.val) := Nat.add_lt_add_left tail _
    _ = (u j+1)*B^(r-1-j.val) := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ v j*B^(r-1-j.val) := Nat.mul_le_mul_right _ drop
    _ ≤ _ := Nat.le_add_right _ _

theorem printedPrivateWeight_length {r d ℓ : ℕ}
    (v : Fin r → ℕ) (degree : (∑ i, v i) ≤ ℓ) :
    printedPrivateWeight d v ≤ ℓ*(d+2)^(r+1) := by
  let B := d+2
  have pB : 0 < B := by unfold B; omega
  change _ ≤ ℓ*B^(r+1)
  have low : B^(r-1) ≤ B^r := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  calc
    printedPrivateWeight d v ≤ B^r*ℓ+ℓ*B^(r-1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ degree) (digits_bound pB v degree)
    _ ≤ B^r*ℓ+ℓ*B^r := Nat.add_le_add_left (Nat.mul_le_mul_left _ low) _
    _ = (ℓ*B^r)*2 := by ring
    _ ≤ (ℓ*B^r)*B := Nat.mul_le_mul_left _ (by unfold B; omega)
    _ = ℓ*B^(r+1) := by rw [pow_succ,Nat.mul_assoc]

/-- The printed bound on the number of replacements on a branch. -/
theorem printedReplacementLength {r d ℓ n : ℕ}
    (path : ℕ → Fin r → ℕ) (degree : (∑ i, path 0 i) ≤ ℓ)
    (drop : ∀ i < n, printedPrivateWeight d (path (i+1)) < printedPrivateWeight d (path i)) :
    n ≤ ℓ*(d+2)^(r+1) := by
  have length (m : ℕ) : m ≤ n → m+printedPrivateWeight d (path m) ≤
      printedPrivateWeight d (path 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have mlt : m < n := by omega
      have left := ih mlt.le
      have step := drop m mlt
      omega
  exact (by have bound := length n le_rfl; omega : n ≤ printedPrivateWeight d (path 0)).trans
    (printedPrivateWeight_length (path 0) degree)

end
end I4Contacto
