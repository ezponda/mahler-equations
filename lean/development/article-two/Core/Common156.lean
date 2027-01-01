import Core.World155
noncomputable section
namespace II156
open II150 Finset
variable {C : Type} [Field C] {n : ℕ}

def den (d : Fin n → Polynomial C) := ∏ i, d i
def rest (d : Fin n → Polynomial C) (i : Fin n) := ∏ j ∈ Finset.univ.erase i, d j
def embed (n : ℕ) : Polynomial C →ₐ[C] TestPoly C n := Polynomial.aeval (MvPolynomial.X none)
def num (d : Fin n → Polynomial C) (p : Fin n → TestPoly C n) (i : Fin n) :=
  embed n (rest d i) * p i

theorem den_eq (d : Fin n → Polynomial C) (i : Fin n) : den d = rest d i * d i :=
  (prod_erase_mul _ d (mem_univ i)).symm

theorem degEmbed (n : ℕ) (f : Polynomial C) : (embed n f).totalDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [map_mul,map_pow,embed,Polynomial.aeval_X,Polynomial.aeval_C]
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [MvPolynomial.algebraMap_eq,MvPolynomial.totalDegree_C,zero_add,MvPolynomial.totalDegree_X_pow]
  exact Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)

theorem degDivision (d : Fin n → Polynomial C) {B : ℕ}
    (h : ∀ i, (d i).natDegree ≤ B) (s : Finset (Fin n)) :
    (∏ i ∈ s, d i).natDegree ≤ n*B := by
  apply (Polynomial.natDegree_prod_le ..).trans
  apply (sum_le_sum (s:=s) (fun i _ => h i)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by simpa using card_le_univ s)

theorem common (d : Fin n → Polynomial C) (p : Fin n → TestPoly C n) (B : ℕ)
    (h : ∀ i, (d i).coeff 0 ≠ 0 ∧ (d i).natDegree ≤ B ∧ (p i).totalDegree ≤ B) :
    (den d).coeff 0 ≠ 0 ∧ (den d).natDegree ≤ (n+1)*B+2 ∧
    (Polynomial.X * den d).natDegree ≤ (n+1)*B+2 ∧
    ∀ i, (num d p i).totalDegree ≤ (n+1)*B+2 := by
  have b := degDivision d (fun i => (h i).2.1)
  have bd : (den d).natDegree ≤ n*B := b univ
  rw [Nat.succ_mul]
  refine ⟨?_,by omega,?_,?_⟩
  · change Polynomial.constantCoeff (∏ i, d i) ≠ 0
    rw [map_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => (h i).1)
  · apply (Polynomial.natDegree_mul_le ..).trans
    rw [Polynomial.natDegree_X]
    omega
  · intro i
    apply (MvPolynomial.totalDegree_mul ..).trans
    have e : (embed n (rest d i)).totalDegree ≤ n*B := (degEmbed n _).trans (b _)
    exact (Nat.add_le_add e (h i).2.2).trans (by omega)
