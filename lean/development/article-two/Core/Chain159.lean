import Core.Return157
noncomputable section
namespace II159
open Polynomial
def bin (h j i : ℕ) := (((1+Polynomial.X)^h - 1 : Polynomial ℤ)^i).coeff j

private theorem factorX (h : ℕ) :
    ∃ Q : Polynomial ℤ, (1+X)^h - 1 = X * Q ∧ Q.coeff 0 = (h : ℤ) ∧ Q.coeff 1 = (h.choose 2 : ℤ) := by
  have hd : (X : Polynomial ℤ) ∣ (1+X)^h - 1 := by
    rw [X_dvd_iff,coeff_sub,coeff_one_add_X_pow]; simp
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q,hQ,?_ ,?_⟩
  · rw [← coeff_X_mul Q 0,← hQ,coeff_sub,coeff_one_add_X_pow]; simp [coeff_one]
  · rw [← coeff_X_mul Q 1,← hQ,coeff_sub,coeff_one_add_X_pow]; simp [coeff_one]

theorem diag (h j : ℕ) : bin h j j = (h:ℤ)^j := by
  obtain ⟨Q,hQ,h0,_⟩ := factorX h
  unfold bin
  rw [hQ,mul_pow,coeff_X_pow_mul']
  simp only [le_refl,↓reduceIte,Nat.sub_self,← constantCoeff_apply,map_pow,constantCoeff_apply Q,h0]

theorem subdiag (h j : ℕ) : bin h (j+1) j = j * (h:ℤ)^(j-1) * (h.choose 2 : ℤ) := by
  obtain ⟨Q,hQ,h0,h1⟩ := factorX h
  have der (A : Polynomial ℤ) : constantCoeff (derivative A) = A.coeff 1 := by
    rw [constantCoeff_apply,coeff_derivative]; simp
  unfold bin
  rw [hQ,mul_pow,add_comm j 1,coeff_X_pow_mul,← der,derivative_pow,map_mul,map_mul,
      constantCoeff_apply (C _),coeff_C_zero,map_pow,constantCoeff_apply Q,h0,der,h1]

theorem chain (h j n : ℕ) :
    (((h*n).choose j : ℕ) : ℤ) = ∑ i ∈ Finset.range (j+1), bin h j i * (n.choose i : ℤ) := by
  rw [← coeff_one_add_X_pow, pow_mul]
  have eq : ((1+X : Polynomial ℤ)^h)^n = (((1+X)^h-1)+1)^n := by simp
  rw [eq,add_pow,finsetSum_coeff]
  simp only [one_pow,mul_one,coeff_mul_natCast]
  by_cases hn : n ≤ j
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
    intro i _ hi
    simp only [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega)))
    intro i _ hi
    simp only [Finset.mem_range] at hi
    obtain ⟨Q,hQ,_,_⟩ := factorX h
    unfold bin
    rw [hQ,mul_pow,coeff_X_pow_mul',ite_eq_right (by omega),zero_mul]

end II159
