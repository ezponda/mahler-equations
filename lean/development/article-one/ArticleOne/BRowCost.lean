import ArticleOne.BAction
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype J] {α : K} {L : Lattice α} {G B : ℕ}

omit [Fintype J] in
theorem Acts.poly (f : Polynomial K) (deg : f.natDegree ≤ G)
    (b : ∀ i, smallInt B (f.coeff i)) : Acts L G ((G+1)*B) (C f : ZPoly J) := by
  have E : f = ∑ n ∈ Finset.range (G+1), Polynomial.C (f.coeff n)*Polynomial.X^n := by
    ext n
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n < G+1
    · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
      · simp
      intro i _ ne
      simp [Ne.symm ne]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Finset.sum_eq_zero]
    intro i hi
    simp [show n ≠ i by have := Finset.mem_range.mp hi; omega]
  rw [E,map_sum]
  nth_rw 1 [← Finset.card_range (G+1)]
  apply Acts.sum
  intro i hi
  rw [map_mul,map_pow]
  exact ((Acts.const (b i)).mul (Acts.z.pow i)).mono
    (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (by simp)

omit [Fintype J] in
theorem Acts.den (G : ℕ) : Acts L G 2 (C (I6B.den G) : ZPoly J) := by
  rw [I6B.den,map_sub,map_one,map_pow]
  change Acts L G (1+1) _
  exact (Acts.one.mono (Nat.zero_le G) (le_refl 1)).sub
    ((Acts.z.pow G).mono (g := G) (b := 1) (by simp) (by simp))

def rowCost (k G B : ℕ) := (G+1)*B+k*(B*2)

theorem row_action (A : I → J → K) (f : I → Polynomial K) (d : ℕ)
    (ba : ∀ i j, smallInt B ((d : K)*A i j)) (bf : ∀ i n, smallInt B ((d : K)*((f i).coeff n)))
    (deg : ∀ i, (f i).natDegree ≤ G) (i : I) :
    Acts L G (rowCost (Fintype.card J) G B) (rowPoly A f d G i) := by
  unfold rowPoly rowCost
  apply Acts.add
  · exact Acts.poly _ ((Polynomial.natDegree_C_mul_le _ _).trans (deg i))
      (fun n => by rw [Polynomial.coeff_C_mul]; exact bf i n)
  rw [← Finset.card_univ]
  apply Acts.sum
  intro j _
  rw [map_mul]
  exact (((Acts.const (ba i j)).mul (Acts.den G)).mul (Acts.var j)).mono (by simp) (by simp)
end I6B
